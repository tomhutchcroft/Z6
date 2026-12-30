module
public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.AttachmentNormalizationAux
import PercLib.Percolation.Bond.ClusterLaw
import PercLib.Percolation.Bond.IntensityMonotone
import PercLib.Probability.Superposition
import PercLib.Probability.DeterministicModification
/-! # Future distinct seed mean mass -/
@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary59
abbrev Site := Fin 6 → ℤ
abbrev Sample := (Bond → Bool) × (Bond → Bool)
abbrev Edge := Sym2 Site
abbrev Cfg := PercLib.Percolation.Bond.Config Site
def outerEdges (U : Finset Site) : Set Edge := {e | ∀ z ∈ e, z ∉ U}
def innerSeedEdges (A B : Finset Site) : Set Edge := {e | (∀ z ∈ e, z ∈ A) ∨ (∀ z ∈ e, z ∈ B)}
open Classical in
noncomputable def forcedUnion (I : Set Edge) (ω r : Bond → Bool) : Bond → Bool := fun e => if e.1 ∈ I then true else ω e || r e
theorem measurable_forcedUnion (I : Set Edge) : Measurable (fun q : Sample => forcedUnion I q.1 q.2) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold forcedUnion
  split_ifs
  · exact measurable_const
  · fun_prop
theorem forcedUnion_toBondConfig (I : Set Edge) (p : Cfg × Cfg) : forcedUnion I (Bridge.toBondConfig p.1) (Bridge.toBondConfig p.2) = Bridge.toBondConfig ((p.1 ∪ p.2) ∪ I) := by
  classical
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [Bridge.toBondConfig_apply]
  simp only [forcedUnion, Set.mem_union]
  by_cases hi : e.1 ∈ I
  · simp [hi]
  · simp [hi, Bridge.toBondConfig_apply, Bool.or_eq_true, or_comm]
open Classical in
theorem wire_law (O I : Set Edge) (p r : Edge → unitInterval) : ((PercLib.Probability.prodBernoulli p).prod
      (PercLib.Probability.prodBernoulli r)).map
        (fun z : Cfg × Cfg => (z.1 ∩ O ∪ z.2 ∩ Oᶜ) ∪ I) = PercLib.Probability.prodBernoulli
        (fun e => if e ∈ I then 1 else if e ∈ O then p e else r e) := by
  classical
  let mask : Cfg × Cfg → Cfg × Cfg := fun z => (z.1 ∩ O, z.2 ∩ Oᶜ)
  let merge : Cfg × Cfg → Cfg := fun z => z.1 ∪ z.2
  have hm : Measurable mask := by dsimp [mask]; fun_prop
  have hu : Measurable merge := measurable_fst.union measurable_snd
  change ((PercLib.Probability.prodBernoulli p).prod
    (PercLib.Probability.prodBernoulli r)).map ((· ∪ I) ∘ merge ∘ mask) = _
  rw [← Measure.map_map (by fun_prop) (hu.comp hm), ← Measure.map_map hu hm]
  unfold mask
  have hmask : (fun z : Cfg × Cfg => (z.1 ∩ O, z.2 ∩ Oᶜ)) = Prod.map (· ∩ O) (· ∩ Oᶜ) := rfl
  rw [hmask]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), PercLib.Probability.prodBernoulli_map_inter, PercLib.Probability.prodBernoulli_map_inter, PercLib.Probability.prodBernoulli_prod_map_union,
    PercLib.Probability.prodBernoulli_map_union]
  congr 1
  funext e
  by_cases hi : e ∈ I <;> by_cases ho : e ∈ O <;> simp [hi, ho]
open Classical in
theorem masked_superposition_law (O I : Set Edge)
    (p r : Edge → unitInterval) : ((PercLib.Probability.prodBernoulli p).prod
      (PercLib.Probability.prodBernoulli r)).map
        (fun z : Cfg × Cfg => (z.1 ∩ O ∪ z.2) ∪ I) = PercLib.Probability.prodBernoulli
        (fun e => if e ∈ I then 1 else
          if e ∈ O then unitInterval.symm (unitInterval.symm (p e) * unitInterval.symm (r e))
          else r e) := by
  classical
  let mask : Cfg × Cfg → Cfg × Cfg := Prod.map (· ∩ O) id
  let merge : Cfg × Cfg → Cfg := fun z => z.1 ∪ z.2
  have hm : Measurable mask := by dsimp [mask]; fun_prop
  have hu : Measurable merge := measurable_fst.union measurable_snd
  change ((PercLib.Probability.prodBernoulli p).prod
    (PercLib.Probability.prodBernoulli r)).map ((· ∪ I) ∘ merge ∘ mask) = _
  rw [← Measure.map_map (by fun_prop) (hu.comp hm), ← Measure.map_map hu hm]
  unfold mask
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, PercLib.Probability.prodBernoulli_map_inter, PercLib.Probability.prodBernoulli_prod_map_union, PercLib.Probability.prodBernoulli_map_union]
  congr 1
  funext e
  by_cases hi : e ∈ I <;> by_cases ho : e ∈ O <;> simp [hi, ho]
theorem measurable_seedConfig (A : Finset Site) : Measurable (fun q : Sample => seedConfig A q.1 q.2) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst
theorem measurable_merged (A B : Finset Site) : Measurable (fun q : Sample => ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a) := by
  classical
  have hcfg := (measurable_seedConfig A).comp
    ((measurable_seedConfig B).prodMk measurable_snd)
  apply Measurable.of_mem
  intro v
  simp only [mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp ((Bridge.measurable_cluster a).comp hcfg)))
theorem measurable_distinct (A B : Finset Site) : MeasurableSet {q : Sample |
      (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a) ≠
        (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b)} := by
  let f : Sample → Set Site := fun q => ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a
  let g : Sample → Set Site := fun q => ⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b
  change MeasurableSet {q | f q ≠ g q}
  have heq : {q : Sample | f q = g q} = ⋂ v : Site, {q | v ∈ f q ↔ v ∈ g q} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    exact Set.ext_iff
  rw [← Set.compl_ofPred, heq]
  exact (MeasurableSet.iInter fun v => (MeasurableSet.iff
      ((measurable_merged A B) (measurableSet_mem v))
      ((measurable_merged B A) (measurableSet_mem v)))).compl
theorem cluster_eq_of_agree_touching (A : Finset Site) (x : Site)
    (hx : x ∈ A) (ω ω' : Bond → Bool)
    (hag : ∀ e : Bond, (∃ a ∈ A, a ∈ e.1) → ω e = ω' e) : (cluster ω x = (A : Set Site)) ↔ cluster ω' x = (A : Set Site) := by
  let p := Bridge.ofBondConfig ω
  let p' := Bridge.ofBondConfig ω'
  have hmask : p ∩ {e : Sym2 Site | ∃ a ∈ e, a ∈ A} = p' ∩ {e : Sym2 Site | ∃ a ∈ e, a ∈ A} := by
    ext e
    by_cases he : ∃ a ∈ e, a ∈ A
    · have hA : ∃ a ∈ A, a ∈ e := by
        obtain ⟨a, hae, haA⟩ := he
        exact ⟨a, haA, hae⟩
      by_cases hd : e.IsDiag
      · simp [p, p', Bridge.ofBondConfig, hd]
      · have hb : (⟨e, hd⟩ : Bond).1 = e := rfl
        have heq := hag ⟨e, hd⟩ (by simpa only [hb] using hA)
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, he, and_true]
        simp [p, p', Bridge.mem_ofBondConfig, hd, heq]
    · simp [he]
  have h := PercLib.Percolation.Bond.cluster_eq_finset_determined x A hx p
  have h' := PercLib.Percolation.Bond.cluster_eq_finset_determined x A hx p'
  rw [Bridge.cluster_eq_ofBondConfig ω x, Bridge.cluster_eq_ofBondConfig ω' x]
  apply h.trans
  rw [hmask]
  exact h'.symm
theorem pair_cluster_eq_of_agree_touching (A B : Finset Site)
    (x y : Site) (hx : x ∈ A) (hy : y ∈ B) (ω ω' : Bond → Bool)
    (hag : ∀ e : Bond, (∃ z ∈ A ∪ B, z ∈ e.1) → ω e = ω' e) : (cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)) ↔
      cluster ω' x = (A : Set Site) ∧ cluster ω' y = (B : Set Site) := by
  apply and_congr
  · apply cluster_eq_of_agree_touching A x hx
    intro e he
    apply hag e
    obtain ⟨z, hz, hze⟩ := he
    exact ⟨z, Finset.mem_union_left B hz, hze⟩
  · apply cluster_eq_of_agree_touching B y hy
    intro e he
    apply hag e
    obtain ⟨z, hz, hze⟩ := he
    exact ⟨z, Finset.mem_union_right A hz, hze⟩
theorem pair_cluster_exterior_indep (L : ℕ) (β : ℝ≥0)
    (A B : Finset Site) (x y : Site) (hx : x ∈ A) (hy : y ∈ B)
    {E : Set (Bond → Bool)} (hE : MeasurableSet E)
    (hEout : ∀ ω ω' : Bond → Bool, (∀ e : Bond, (∀ z ∈ e.1, z ∉ A ∪ B) → ω e = ω' e) → (ω ∈ E ↔ ω' ∈ E)) : percolationMeasure L β
        ({ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)} ∩ E) = percolationMeasure L β
          {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)} * percolationMeasure L β E := by
  classical
  let S : Set (Sym2 Site) := {e | ∃ z ∈ e, z ∈ A ∪ B}
  let T : Set (Sym2 Site) := {e | ∀ z ∈ e, z ∉ A ∪ B}
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro e heS heT
    obtain ⟨z, hze, hzU⟩ := heS
    exact heT z hze hzU
  let P : Set (Bond → Bool) := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
  have hP : MeasurableSet P := ((Bridge.measurable_cluster x) (measurableSet_singleton (A : Set Site))).inter
      ((Bridge.measurable_cluster y) (measurableSet_singleton (B : Set Site)))
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β
  let P' : Set (PercLib.Percolation.Bond.Config Site) := Bridge.toBondConfig ⁻¹' P
  let E' : Set (PercLib.Percolation.Bond.Config Site) := Bridge.toBondConfig ⁻¹' E
  have hP' : MeasurableSet P' := hP.preimage Bridge.measurable_toBondConfig
  have hE' : MeasurableSet E' := hE.preimage Bridge.measurable_toBondConfig
  have hPd : ∀ ω ω' : PercLib.Percolation.Bond.Config Site, ω ∩ S = ω' ∩ S → (ω ∈ P' ↔ ω' ∈ P') := by
    intro ω ω' hag
    change (cluster (Bridge.toBondConfig ω) x = (A : Set Site) ∧ cluster (Bridge.toBondConfig ω) y = (B : Set Site)) ↔
      (cluster (Bridge.toBondConfig ω') x = (A : Set Site) ∧ cluster (Bridge.toBondConfig ω') y = (B : Set Site))
    apply pair_cluster_eq_of_agree_touching A B x y hx hy
    intro e he
    apply Bool.eq_iff_iff.mpr
    rw [Bridge.toBondConfig_apply, Bridge.toBondConfig_apply]
    have hs : e.1 ∈ S := by
      obtain ⟨z, hzU, hze⟩ := he
      exact ⟨z, hze, hzU⟩
    have hm := congrArg (fun R : Set (Sym2 Site) => e.1 ∈ R) hag
    exact eq_iff_iff.mp (by simpa only [Set.mem_inter_iff, hs, and_true] using hm)
  have hEd : ∀ ω ω' : PercLib.Percolation.Bond.Config Site, ω ∩ T = ω' ∩ T → (ω ∈ E' ↔ ω' ∈ E') := by
    intro ω ω' hag
    apply hEout
    intro e he
    apply Bool.eq_iff_iff.mpr
    rw [Bridge.toBondConfig_apply, Bridge.toBondConfig_apply]
    have ht : e.1 ∈ T := he
    have hm := congrArg (fun R : Set (Sym2 Site) => e.1 ∈ R) hag
    exact eq_iff_iff.mp (by simpa only [Set.mem_inter_iff, ht, and_true] using hm)
  have h := PercLib.Probability.prodBernoulli_inter_of_determined q hST hP' hE' hPd hEd
  rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
    (hP.inter hE), Measure.map_apply Bridge.measurable_toBondConfig hP, Measure.map_apply Bridge.measurable_toBondConfig hE]
  exact h
theorem map_restrict_of_indep {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] (μ : Measure α)
    (P : Set α) (f : α → γ) (hf : Measurable f)
    (hindep : ∀ E : Set γ, MeasurableSet E → μ (P ∩ f ⁻¹' E) = μ P * μ (f ⁻¹' E)) : (μ.restrict P).map f = μ P • μ.map f := by
  ext E hE
  rw [Measure.map_apply hf hE, smul_apply, Measure.map_apply hf hE]
  rw [Measure.restrict_apply (hE.preimage hf), Set.inter_comm]
  exact hindep E hE
theorem closeAt_eq_of_agree_exterior (U : Finset Site) (ω ω' : Bond → Bool)
    (hag : ∀ e : Bond, (∀ z ∈ e.1, z ∉ U) → ω e = ω' e) : closeAt U ω = closeAt U ω' := by
  classical
  funext e
  by_cases ht : ∃ z ∈ U, z ∈ e.1
  · simp [closeAt, ht]
  · have ho : ∀ z ∈ e.1, z ∉ U := by
      intro z hze hzU
      exact ht ⟨z, hzU, hze⟩
    simpa only [closeAt, ht, ite_false] using hag e ho
theorem pair_cluster_conditioned_exterior (L : ℕ) (β : ℝ≥0)
    (A B : Finset Site) (x y : Site) (hx : x ∈ A) (hy : y ∈ B) : let P : Set (Bond → Bool) := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
    ((percolationMeasure L β).restrict P).map (closeAt (A ∪ B)) = percolationMeasure L β P •
        (percolationMeasure L β).map (closeAt (A ∪ B)) := by
  classical
  intro P
  apply map_restrict_of_indep
    (percolationMeasure L β) P (closeAt (A ∪ B)) (measurable_closeAt (A ∪ B))
  intro E hE
  exact pair_cluster_exterior_indep L β A B x y hx hy
    (hE.preimage (measurable_closeAt (A ∪ B))) (fun ω ω' hag => by
      change closeAt (A ∪ B) ω ∈ E ↔ closeAt (A ∪ B) ω' ∈ E
      rw [closeAt_eq_of_agree_exterior (A ∪ B) ω ω' hag])
theorem pair_cluster_conditioned_exterior_product (L : ℕ) (β δ : ℝ≥0)
    (A B : Finset Site) (x y : Site) (hx : x ∈ A) (hy : y ∈ B) : let P : Set (Bond → Bool) := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
    (((percolationMeasure L β).prod (percolationMeasure L δ)).restrict
      (P ×ˢ Set.univ)).map (Prod.map (closeAt (A ∪ B)) id) = percolationMeasure L β P •
        ((percolationMeasure L β).map (closeAt (A ∪ B))).prod
          (percolationMeasure L δ) := by
  intro P
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.map_prod_map _ _ (measurable_closeAt (A ∪ B)) measurable_id, Measure.map_id, pair_cluster_conditioned_exterior L β A B x y hx hy, Measure.prod_smul_left]
theorem superposition_law (L : ℕ) (βs βt : ℝ≥0) (hst : βs ≤ βt) : ((percolationMeasure L βs).prod (percolationMeasure L (βt - βs))).map
        (fun q : Sample => fun e => q.1 e || q.2 e) = percolationMeasure L βt := by
  classical
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βs
  let r := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) (βt - βs)
  have hfun (p : PercLib.Percolation.Bond.Config Site ×
      PercLib.Percolation.Bond.Config Site) : (fun e : Bond => Bridge.toBondConfig p.1 e || Bridge.toBondConfig p.2 e) = Bridge.toBondConfig (p.1 ∪ p.2) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bridge.toBondConfig_apply, Set.mem_union]
  rw [Bridge.percolationMeasure_eq_map L βs, Bridge.percolationMeasure_eq_map L (βt - βs), Bridge.percolationMeasure_eq_map L βt]
  rw [Measure.map_prod_map _ _ Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig, Measure.map_map (by fun_prop)
      (Bridge.measurable_toBondConfig.prodMap Bridge.measurable_toBondConfig)]
  have hcomp : ((fun q : Sample => fun e => q.1 e || q.2 e) ∘
      Prod.map Bridge.toBondConfig Bridge.toBondConfig) = (fun p => Bridge.toBondConfig (p.1 ∪ p.2)) := by
    funext p
    exact hfun p
  rw [hcomp]
  change ((PercLib.Percolation.Bond.law q).prod
      (PercLib.Percolation.Bond.law r)).map
        (Bridge.toBondConfig ∘ fun p => p.1 ∪ p.2) = (PercLib.Percolation.Bond.law
        (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βt)).map
          Bridge.toBondConfig
  simp only [PercLib.Percolation.Bond.law]
  rw [← Measure.map_map Bridge.measurable_toBondConfig (by fun_prop), PercLib.Probability.prodBernoulli_prod_map_union]
  congr 2
  funext e
  rw [← PercLib.Percolation.Bond.intensityProfile_add, add_tsub_cancel_of_le hst]
theorem inner_disjoint_touch (A B : Finset Site) (hAB : Disjoint A B)
    (e : Bond) (hA : ∀ x ∈ e.1, x ∈ A) : ¬ ∃ x ∈ B, x ∈ e.1 := by
  rintro ⟨x, hxB, hxe⟩
  exact (Finset.disjoint_left.mp hAB) (hA x hxe) hxB
/-- Wiring disjoint seeds with shared residual bonds is independent of wiring order. -/
theorem seedConfig_comm (A B : Finset Site) (hAB : Disjoint A B)
    (ω r : Bond → Bool) : seedConfig A (seedConfig B ω r) r = seedConfig B (seedConfig A ω r) r := by
  classical
  funext e
  let TA : Prop := ∃ x ∈ A, x ∈ e.1
  let TB : Prop := ∃ x ∈ B, x ∈ e.1
  let IA : Prop := ∀ x ∈ e.1, x ∈ A
  let IB : Prop := ∀ x ∈ e.1, x ∈ B
  have hIA : IA → ¬ TB := inner_disjoint_touch A B hAB e
  have hIB : IB → ¬ TA := inner_disjoint_touch B A hAB.symm e
  dsimp only [seedConfig]
  change (if TA then (if IA then true else r e) else if TB then (if IB then true else r e)
      else ω e) = (if TB then (if IB then true else r e) else if TA then (if IA then true else r e)
      else ω e)
  by_cases ta : TA <;> by_cases tb : TB <;> by_cases ia : IA <;>
    by_cases ib : IB <;> simp [ta, tb, ia, ib] at *
theorem double_seedConfig_wire (A B : Finset Site) (hAB : Disjoint A B)
    (p : Cfg × Cfg) : seedConfig A
        (seedConfig B (Bridge.toBondConfig p.1) (Bridge.toBondConfig p.2))
        (Bridge.toBondConfig p.2) = Bridge.toBondConfig
        ((p.1 ∩ outerEdges (A ∪ B) ∪ p.2 ∩ (outerEdges (A ∪ B))ᶜ) ∪
          innerSeedEdges A B) := by
  classical
  funext e
  have hIA : (∀ x ∈ e.1, x ∈ A) → ¬ (∃ x ∈ B, x ∈ e.1) := inner_disjoint_touch A B hAB e
  have hIB : (∀ x ∈ e.1, x ∈ B) → ¬ (∃ x ∈ A, x ∈ e.1) := inner_disjoint_touch B A hAB.symm e
  have houter : e.1 ∈ outerEdges (A ∪ B) ↔
      ¬ (∃ x ∈ A, x ∈ e.1) ∧ ¬ (∃ x ∈ B, x ∈ e.1) := by
    simp only [outerEdges, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · intro h
      constructor
      · rintro ⟨x, hx, hxe⟩
        exact (h x hxe) (Or.inl hx)
      · rintro ⟨x, hx, hxe⟩
        exact (h x hxe) (Or.inr hx)
    · rintro ⟨ha, hb⟩ x hxe hx
      cases hx with
      | inl hx => exact ha ⟨x, hx, hxe⟩
      | inr hx => exact hb ⟨x, hx, hxe⟩
  have hinner : e.1 ∈ innerSeedEdges A B ↔
      (∀ x ∈ e.1, x ∈ A) ∨ (∀ x ∈ e.1, x ∈ B) := Iff.rfl
  have he : ∃ x : Site, x ∈ e.1 := by
    rcases e with ⟨d, _⟩
    induction d using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have hIAtouch (h : ∀ x ∈ e.1, x ∈ A) : ∃ x ∈ A, x ∈ e.1 := by
    obtain ⟨x, hx⟩ := he
    exact ⟨x, h x hx, hx⟩
  have hIBtouch (h : ∀ x ∈ e.1, x ∈ B) : ∃ x ∈ B, x ∈ e.1 := by
    obtain ⟨x, hx⟩ := he
    exact ⟨x, h x hx, hx⟩
  apply Bool.eq_iff_iff.mpr
  simp only [seedConfig, Bridge.toBondConfig_apply, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
  by_cases ta : ∃ x ∈ A, x ∈ e.1 <;>
    by_cases tb : ∃ x ∈ B, x ∈ e.1 <;>
      by_cases ia : ∀ x ∈ e.1, x ∈ A <;>
        by_cases ib : ∀ x ∈ e.1, x ∈ B <;>
          first
          | exact (hIA ia tb).elim
          | exact (hIB ib ta).elim
          | exact (ta (hIAtouch ia)).elim
          | exact (tb (hIBtouch ib)).elim
          | simp [houter, hinner, ta, tb, ia, ib, Bridge.toBondConfig_apply, or_comm]
theorem closeAt_toBondConfig (U : Finset Site) (p : Cfg) : closeAt U (Bridge.toBondConfig p) = Bridge.toBondConfig (p ∩ outerEdges U) := by
  classical
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [Bridge.toBondConfig_apply]
  by_cases ht : ∃ z ∈ U, z ∈ e.1
  · have ho : e.1 ∉ outerEdges U := by
      obtain ⟨z, hzU, hze⟩ := ht
      exact fun h => h z hze hzU
    simp [closeAt, ht, ho]
  · have ho : e.1 ∈ outerEdges U := by
      intro z hze hzU
      exact ht ⟨z, hzU, hze⟩
    simp [closeAt, ht, ho, Bridge.toBondConfig_apply]
open Classical in
theorem double_seed_law (L : ℕ) (βt δ : ℝ≥0)
    (A B : Finset Site) (hAB : Disjoint A B) : ((percolationMeasure L βt).prod (percolationMeasure L δ)).map
        (fun q : Sample => seedConfig A (seedConfig B q.1 q.2) q.2) = (PercLib.Probability.prodBernoulli
        (fun e => if e ∈ innerSeedEdges A B then 1 else
          if e ∈ outerEdges (A ∪ B) then
            PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βt e
          else PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) δ e)).map
        Bridge.toBondConfig := by
  classical
  have hseed : Measurable (fun q : Sample => seedConfig A (seedConfig B q.1 q.2) q.2) := (measurable_seedConfig A).comp ((measurable_seedConfig B).prodMk measurable_snd)
  rw [Bridge.percolationMeasure_eq_map L βt, Bridge.percolationMeasure_eq_map L δ, Measure.map_prod_map _ _ Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig, Measure.map_map hseed
      (Bridge.measurable_toBondConfig.prodMap Bridge.measurable_toBondConfig)]
  let wire : Cfg × Cfg → Cfg := fun p => (p.1 ∩ outerEdges (A ∪ B) ∪ p.2 ∩ (outerEdges (A ∪ B))ᶜ) ∪
      innerSeedEdges A B
  have hcomp : ((fun q : Sample => seedConfig A (seedConfig B q.1 q.2) q.2) ∘
      Prod.map Bridge.toBondConfig Bridge.toBondConfig) = Bridge.toBondConfig ∘ wire := by
    funext p
    exact double_seedConfig_wire A B hAB p
  rw [hcomp, ← Measure.map_map Bridge.measurable_toBondConfig (by dsimp [wire]; fun_prop)]
  exact congrArg (Measure.map Bridge.toBondConfig)
    (wire_law (outerEdges (A ∪ B)) (innerSeedEdges A B)
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βt)
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) δ))
open Classical in
theorem masked_seed_law (L : ℕ) (βs βt : ℝ≥0) (hst : βs ≤ βt)
    (A B : Finset Site) : (((percolationMeasure L βs).map (closeAt (A ∪ B))).prod
      (percolationMeasure L (βt - βs))).map
        (fun q : Sample => forcedUnion (innerSeedEdges A B) q.1 q.2) = (PercLib.Probability.prodBernoulli
        (fun e => if e ∈ innerSeedEdges A B then 1 else
          if e ∈ outerEdges (A ∪ B) then
            PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βt e
          else PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L)
            (βt - βs) e)).map Bridge.toBondConfig := by
  classical
  let U := A ∪ B
  let O := outerEdges U
  let I := innerSeedEdges A B
  let qs := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βs
  let qr := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) (βt - βs)
  have hclose : Measurable (closeAt U ∘ Bridge.toBondConfig) := (measurable_closeAt U).comp Bridge.measurable_toBondConfig
  have hcomp : ((fun q : Sample => forcedUnion I q.1 q.2) ∘
        Prod.map (closeAt U ∘ Bridge.toBondConfig) Bridge.toBondConfig) = Bridge.toBondConfig ∘
        (fun p : Cfg × Cfg => (p.1 ∩ O ∪ p.2) ∪ I) := by
    funext p
    change forcedUnion I (closeAt U (Bridge.toBondConfig p.1))
      (Bridge.toBondConfig p.2) = Bridge.toBondConfig ((p.1 ∩ O ∪ p.2) ∪ I)
    rw [closeAt_toBondConfig U p.1]
    exact forcedUnion_toBondConfig I (p.1 ∩ O, p.2)
  rw [Bridge.percolationMeasure_eq_map L βs, Bridge.percolationMeasure_eq_map L (βt - βs), Measure.map_map (measurable_closeAt U) Bridge.measurable_toBondConfig,
    Measure.map_prod_map _ _ hclose Bridge.measurable_toBondConfig, Measure.map_map (measurable_forcedUnion I)
      (hclose.prodMap Bridge.measurable_toBondConfig), hcomp]
  rw [← Measure.map_map Bridge.measurable_toBondConfig (by fun_prop)]
  simp only [PercLib.Percolation.Bond.law]
  rw [masked_superposition_law O I qs qr]
  congr 2
  funext e
  change (if e ∈ I then 1 else if e ∈ O then
      unitInterval.symm (unitInterval.symm (qs e) * unitInterval.symm (qr e)) else qr e) = (if e ∈ I then 1 else if e ∈ O then
      PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) βt e else qr e)
  by_cases hi : e ∈ I
  · simp [hi]
  · by_cases ho : e ∈ O
    · simp only [hi, ho, ite_true, ite_false]
      rw [← PercLib.Percolation.Bond.intensityProfile_add, add_tsub_cancel_of_le hst]
    · simp [hi, ho]
theorem conditioned_pair_growth_law (L : ℕ) (βs βt : ℝ≥0)
    (hst : βs ≤ βt) (A B : Finset Site) (hAB : Disjoint A B)
    (x y : Site) (hx : x ∈ A) (hy : y ∈ B) : let P : Set (Bond → Bool) := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
    (((percolationMeasure L βs).prod (percolationMeasure L (βt - βs))).restrict
        (P ×ˢ Set.univ)).map
      (fun q : Sample => forcedUnion (innerSeedEdges A B) (closeAt (A ∪ B) q.1) q.2) = percolationMeasure L βs P •
        ((percolationMeasure L βt).prod (percolationMeasure L (βt - βs))).map
          (fun q : Sample => seedConfig A (seedConfig B q.1 q.2) q.2) := by
  classical
  intro P
  let I := innerSeedEdges A B
  let U := A ∪ B
  have hmap : Measurable (Prod.map (closeAt U) (id : (Bond → Bool) → Bond → Bool)) := (measurable_closeAt U).prodMap measurable_id
  have hcomp : (fun q : Sample => forcedUnion I (closeAt U q.1) q.2) = (fun q : Sample => forcedUnion I q.1 q.2) ∘ Prod.map (closeAt U) id := rfl
  rw [hcomp, ← Measure.map_map (measurable_forcedUnion I) hmap, pair_cluster_conditioned_exterior_product L βs (βt - βs) A B x y hx hy, Measure.map_smul]
  rw [masked_seed_law L βs βt hst A B, double_seed_law L βt (βt - βs) A B hAB]
  exact (measurable_forcedUnion I).aemeasurable
theorem cluster_eq_of_redundant_edges (ω η : Bond → Bool)
    (hle : ω ≤ η)
    (hred : ∀ (a b : Site) (h : a ≠ b), η ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b ∈ cluster ω a)
    (x : Site) : cluster η x = cluster ω x := by
  apply Set.Subset.antisymm
  · intro z hz
    induction hz with
    | refl => exact mem_cluster_self ω x
    | @tail a b hab hab' ih =>
      obtain ⟨hne, hopen⟩ := hab'
      exact ih.trans (hred a b hne hopen)
  · exact cluster_mono hle x
theorem open_edge_touching_cluster_internal (ω : Bond → Bool)
    (A : Finset Site) (x : Site) (hA : cluster ω x = (A : Set Site))
    (e : Bond) (ht : ∃ a ∈ A, a ∈ e.1) (hopen : ω e = true) : ∀ z ∈ e.1, z ∈ A := by
  rcases e with ⟨d, hd⟩
  induction d using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hd
    have hconn : v ∈ cluster ω u := Relation.ReflTransGen.single ⟨huv, hopen⟩
    have hconn' : u ∈ cluster ω v := (mem_cluster_comm ω u v).mp hconn
    obtain ⟨a, ha, hamem⟩ := ht
    rcases Sym2.mem_iff.mp hamem with haeq | haeq
    · subst a
      have hu : u ∈ cluster ω x := by rw [hA]; exact ha
      have hv : v ∈ A := by
        rw [cluster_eq_of_mem hu, hA] at hconn
        exact hconn
      exact Sym2.forall_mem_pair.mpr ⟨ha, hv⟩
    · subst a
      have hv : v ∈ cluster ω x := by rw [hA]; exact ha
      have hu : u ∈ A := by
        rw [cluster_eq_of_mem hv, hA] at hconn'
        exact hconn'
      exact Sym2.forall_mem_pair.mpr ⟨hu, ha⟩
theorem seedConfig_internal (A : Finset Site) (ω r : Bond → Bool)
    {a b : Site} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : seedConfig A ω r ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ = true := by
  classical
  have ht : ∃ c ∈ A, c ∈ (s(a, b) : Sym2 Site) := ⟨a, ha, Sym2.mem_mk_left a b⟩
  have hi : ∀ c ∈ (s(a, b) : Sym2 Site), c ∈ A := by
    intro c hc
    rcases Sym2.mem_iff.mp hc with rfl | rfl
    · exact ha
    · exact hb
  simp only [seedConfig]
  split_ifs <;> simp_all
theorem seed_subset_cluster (A : Finset Site) (ω r : Bond → Bool)
    {a : Site} (ha : a ∈ A) : (A : Set Site) ⊆ cluster (seedConfig A ω r) a := by
  intro b hb
  by_cases h : a = b
  · subst b
    exact mem_cluster_self _ a
  · exact Relation.ReflTransGen.single ⟨h, seedConfig_internal A ω r ha hb h⟩
theorem merged_eq_cluster (A B : Finset Site) (ω r : Bond → Bool)
    {a : Site} (ha : a ∈ A) : (⋃ b ∈ A, cluster (seedConfig A (seedConfig B ω r) r) b) = cluster (seedConfig A (seedConfig B ω r) r) a := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    rw [cluster_eq_of_mem (seed_subset_cluster A (seedConfig B ω r) r ha hb)] at hxb
    exact hxb
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩
open Classical in
theorem weighted_cluster_partition (ω : Bond → Bool) (A : Set Site)
    (G : Site → Set Site → ℝ≥0∞) : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, ∑' b : B.1, G b B.1) = ∑' b : Site, if cluster ω b = A then 0 else G b (cluster ω b) := by
  classical
  let E : (Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, B.1) ≃
      {b : Site // cluster ω b ≠ A} := {
    toFun p := ⟨p.2.1, by
      rcases p with ⟨⟨B, ⟨⟨x, hx⟩, hB⟩⟩, ⟨b, hb⟩⟩
      have hbc : cluster ω b = B := (cluster_eq_of_mem (hx.symm ▸ hb)).trans hx
      exact hbc ▸ hB⟩
    invFun b := ⟨⟨cluster ω b.1, ⟨⟨b.1, rfl⟩, b.2⟩⟩, ⟨b.1, mem_cluster_self ω b.1⟩⟩
    left_inv p := by
      rcases p with ⟨⟨B, ⟨⟨x, hx⟩, hB⟩⟩, ⟨b, hb⟩⟩
      apply Sigma.subtype_ext
      · exact Subtype.ext ((cluster_eq_of_mem (hx.symm ▸ hb)).trans hx)
      · rfl
    right_inv b := Subtype.ext rfl }
  calc
    _ = ∑' p : Σ B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, B.1, G p.2.1 p.1.1 := (tsum_sigma' ..).symm
    _ = ∑' b : {b : Site // cluster ω b ≠ A}, G b.1 (cluster ω b.1) := by
      rw [← E.tsum_eq]
      apply tsum_congr
      intro p
      rcases p with ⟨⟨B, ⟨⟨x, hx⟩, hB⟩⟩, ⟨b, hb⟩⟩
      change G b B = G b (cluster ω b)
      rw [(cluster_eq_of_mem (hx.symm ▸ hb)).trans hx]
    _ = _ := by
      let T : Set Site := {b | cluster ω b ≠ A}
      change (∑' b : T, G b.1 (cluster ω b.1)) = _
      rw [tsum_subtype T (fun b => G b (cluster ω b))]
      apply tsum_congr
      intro b
      by_cases h : cluster ω b = A
      · simp [T, h]
      · simp [T, h]
open Classical in
theorem pair_contact_as_rows (L : ℕ) (ω : Bond → Bool) : (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0}, ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1)) = ∑' a : Site, ∑' b : Site,
        Auxiliary2965.pairRow L (fun _ _ => 1) ω 0 a b := by
  classical
  let A := cluster ω 0
  let G : Site → Set Site → ℝ≥0∞ := fun b C => (∑' a : A, Auxiliary2965.rate L a b) * (C.encard : ℝ≥0∞)
  have hB (B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}) : (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 = ∑' b : B.1, G b B.1 := by
    unfold G mergeRate
    calc
      _ = ∑' a : A, ∑' b : B.1, (B.1.encard : ℝ≥0∞) * ENNReal.ofReal (interaction L (b.1 - a.1)) := by
            rw [← ENNReal.tsum_mul_left]
            congr 1
            funext a
            rw [← ENNReal.tsum_mul_left]
      _ = ∑' b : B.1, ∑' a : A, ENNReal.ofReal (interaction L (b.1 - a.1)) * (B.1.encard : ℝ≥0∞) := by
            rw [tsum_comm]
            apply tsum_congr
            intro b
            apply tsum_congr
            intro a
            ac_rfl
      _ = _ := by
        apply tsum_congr
        intro b
        rw [ENNReal.tsum_mul_right]
  calc
    _ = ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, ∑' b : B.1, G b B.1 := by
          apply tsum_congr
          exact hB
    _ = ∑' b : Site, if cluster ω b = A then 0 else G b (cluster ω b) := weighted_cluster_partition ω A G
    _ = ∑' a : A, ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * ((cluster ω b).encard : ℝ≥0∞) := by
      rw [tsum_comm]
      apply tsum_congr
      intro b
      have heq : cluster ω b = A ↔ b ∈ A := by
        constructor
        · intro h
          rw [← h]
          exact mem_cluster_self ω b
        · exact cluster_eq_of_mem
      by_cases hb : b ∈ A
      · simp [G, heq.mpr hb, hb]
      · simp only [G, hb, heq.not.mpr hb, ite_false, ENNReal.tsum_mul_right]
    _ = _ := by
      rw [tsum_subtype A (fun a => ∑' b : Site, if b ∈ A then 0 else Auxiliary2965.rate L a b * ((cluster ω b).encard : ℝ≥0∞))]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ A
      · rw [Set.indicator_of_mem ha]
        apply tsum_congr
        intro b
        by_cases hb : b ∈ A
        · simp [Auxiliary2965.pairRow, A, ha, hb]
        · simp [Auxiliary2965.pairRow, A, ha, hb]
      · simp [ha, Auxiliary2965.pairRow, A]
theorem old_open_touching_inner (ω : Bond → Bool) (A B : Finset Site)
    (x y : Site) (hA : cluster ω x = (A : Set Site))
    (hB : cluster ω y = (B : Set Site))
    (e : Bond) (ht : ∃ a ∈ A ∪ B, a ∈ e.1) (ho : ω e = true) : e.1 ∈ innerSeedEdges A B := by
  obtain ⟨a, ha, hae⟩ := ht
  simp only [Finset.mem_union] at ha
  rcases ha with ha | ha
  · exact Or.inl (open_edge_touching_cluster_internal ω A x hA e ⟨a, ha, hae⟩ ho)
  · exact Or.inr (open_edge_touching_cluster_internal ω B y hB e ⟨a, ha, hae⟩ ho)
theorem old_open_or_outer_or_inner (ω : Bond → Bool) (A B : Finset Site)
    (x y : Site) (hA : cluster ω x = (A : Set Site))
    (hB : cluster ω y = (B : Set Site))
    (e : Bond) (ho : ω e = true) : e.1 ∈ innerSeedEdges A B ∨ e.1 ∈ outerEdges (A ∪ B) := by
  classical
  by_cases ht : ∃ a ∈ A ∪ B, a ∈ e.1
  · exact Or.inl (old_open_touching_inner ω A B x y hA hB e ht ho)
  · right
    intro z hz hm
    exact ht ⟨z, hm, hz⟩
theorem full_le_wired (ω r : Bond → Bool) (A B : Finset Site)
    (x y : Site) (hA : cluster ω x = (A : Set Site))
    (hB : cluster ω y = (B : Set Site)) : (fun e => ω e || r e) ≤
      forcedUnion (innerSeedEdges A B) (closeAt (A ∪ B) ω) r := by
  classical
  intro e
  by_cases hi : e.1 ∈ innerSeedEdges A B
  · simp [forcedUnion, hi]
  · by_cases hr : r e = true
    · simp [forcedUnion, hi, hr]
    · by_cases ho : ω e = true
      · obtain hii | hext := old_open_or_outer_or_inner ω A B x y hA hB e ho
        · exact False.elim (hi hii)
        · have hnot : ¬∃ a ∈ A ∪ B, a ∈ e.1 := by
            intro h
            obtain ⟨a, ha, hae⟩ := h
            exact hext a hae ha
          have hc : closeAt (A ∪ B) ω e = ω e := by
            simp only [closeAt, hnot, ite_false]
          simp [forcedUnion, hi, hc, ho]
      · simp [forcedUnion, hi, hr, ho]
theorem full_cluster_eq_wired (ω r : Bond → Bool) (A B : Finset Site)
    (x y z : Site) (hA : cluster ω x = (A : Set Site))
    (hB : cluster ω y = (B : Set Site)) : cluster (fun e => ω e || r e) z = cluster (forcedUnion (innerSeedEdges A B) (closeAt (A ∪ B) ω) r) z := by
  classical
  let full : Bond → Bool := fun e => ω e || r e
  let wired : Bond → Bool := forcedUnion (innerSeedEdges A B) (closeAt (A ∪ B) ω) r
  have hωfull : ω ≤ full := by
    intro e
    cases he : ω e <;> simp [full, he]
  have hfullwired : full ≤ wired := full_le_wired ω r A B x y hA hB
  have hred : ∀ (a b : Site) (h : a ≠ b), wired ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr h⟩ = true → b ∈ cluster full a := by
    intro a b hab hw
    let e : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
    by_cases hi : e.1 ∈ innerSeedEdges A B
    · rcases hi with hAA | hBB
      · have ha : a ∈ A := hAA a (Sym2.mem_mk_left a b)
        have hb : b ∈ A := hAA b (Sym2.mem_mk_right a b)
        have hax : a ∈ cluster ω x := by rw [hA]; exact ha
        have hbx : b ∈ cluster ω x := by rw [hA]; exact hb
        have hba : b ∈ cluster ω a := by
          simpa only [cluster_eq_of_mem hax] using hbx
        exact cluster_mono hωfull a hba
      · have ha : a ∈ B := hBB a (Sym2.mem_mk_left a b)
        have hb : b ∈ B := hBB b (Sym2.mem_mk_right a b)
        have hay : a ∈ cluster ω y := by rw [hB]; exact ha
        have hby : b ∈ cluster ω y := by rw [hB]; exact hb
        have hba : b ∈ cluster ω a := by
          simpa only [cluster_eq_of_mem hay] using hby
        exact cluster_mono hωfull a hba
    · have hw' : closeAt (A ∪ B) ω e || r e = true := by
        change (if e.1 ∈ innerSeedEdges A B then true
          else closeAt (A ∪ B) ω e || r e) = true at hw
        cases hc : closeAt (A ∪ B) ω e <;> cases hr : r e <;> simp_all
      have hf : full e = true := by
        by_cases hc : closeAt (A ∪ B) ω e = true
        · have ho : ω e = true := by
            simp [closeAt] at hc
            exact hc.2
          simp [full, ho]
        · have hr : r e = true := by
            cases he : r e <;> simp_all
          simp [full, hr]
      exact Relation.ReflTransGen.single ⟨hab, hf⟩
  have heq := cluster_eq_of_redundant_edges full wired hfullwired hred z
  exact heq.symm
noncomputable def pairScore (C D : Set Site) : ℝ≥0∞ := if C = D then 0 else (C.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞)
theorem measurable_pairScore : Measurable (fun p : Set Site × Set Site => pairScore p.1 p.2) := by
  classical
  have heq : {p : Set Site × Set Site | p.1 = p.2} = ⋂ v : Site, {p | v ∈ p.1 ↔ v ∈ p.2} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Set.ext_iff
  have hm : MeasurableSet {p : Set Site × Set Site | p.1 = p.2} := by
    rw [heq]
    exact MeasurableSet.iInter fun v => MeasurableSet.iff (measurable_fst (measurableSet_mem v))
        (measurable_snd (measurableSet_mem v))
  unfold pairScore
  exact (measurable_const).ite hm
    ((Bridge.measurable_coe_encard.comp measurable_fst).mul
      (Bridge.measurable_coe_encard.comp measurable_snd))
theorem conditioned_pair_score (L : ℕ) (βs βt : ℝ≥0)
    (hst : βs ≤ βt) (A B : Finset Site) (hAB : Disjoint A B)
    (x y : Site) (hx : x ∈ A) (hy : y ∈ B) : let P : Set (Bond → Bool) := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
    let μ := (percolationMeasure L βs).prod (percolationMeasure L (βt - βs))
    let ν := (percolationMeasure L βt).prod (percolationMeasure L (βt - βs))
    (∫⁻ q in P ×ˢ Set.univ, pairScore (cluster (fun e => q.1 e || q.2 e) x)
        (cluster (fun e => q.1 e || q.2 e) y) ∂μ) = percolationMeasure L βs P * ∫⁻ q, pairScore
          (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a)
          (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b) ∂ν := by
  classical
  intro P μ ν
  let W : Sample → Bond → Bool := fun q => forcedUnion (innerSeedEdges A B) (closeAt (A ∪ B) q.1) q.2
  let S : Sample → Bond → Bool := fun q => seedConfig A (seedConfig B q.1 q.2) q.2
  let F : (Bond → Bool) → ℝ≥0∞ := fun ξ => pairScore (cluster ξ x) (cluster ξ y)
  have hmF : Measurable F := measurable_pairScore.comp ((Bridge.measurable_cluster x).prodMk
      (Bridge.measurable_cluster y))
  have hmW : Measurable W := (measurable_forcedUnion (innerSeedEdges A B)).comp
      ((measurable_closeAt (A ∪ B)).comp measurable_fst |>.prodMk measurable_snd)
  have hmS : Measurable S := (measurable_seedConfig A).comp
      ((measurable_seedConfig B).prodMk measurable_snd)
  have hmap := conditioned_pair_growth_law L βs βt hst A B hAB x y hx hy
  change (μ.restrict (P ×ˢ Set.univ)).map W = percolationMeasure L βs P • ν.map S at hmap
  have hlin := congrArg (fun ρ : Measure (Bond → Bool) => ∫⁻ ξ, F ξ ∂ρ) hmap
  rw [lintegral_map hmF hmW, lintegral_smul_measure, lintegral_map hmF hmS, smul_eq_mul] at hlin
  have hP : MeasurableSet P := (measurableSet_cluster_eq x (A : Set Site)).inter
      (measurableSet_cluster_eq y (B : Set Site))
  have hleft : (∫⁻ q in P ×ˢ Set.univ, F (W q) ∂μ) = ∫⁻ q in P ×ˢ Set.univ, pairScore (cluster (fun e => q.1 e || q.2 e) x)
          (cluster (fun e => q.1 e || q.2 e) y) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hP.prod MeasurableSet.univ)] with q hq
    have hω : cluster q.1 x = (A : Set Site) ∧ cluster q.1 y = (B : Set Site) := hq.1
    simp only [F, W]
    rw [← full_cluster_eq_wired q.1 q.2 A B x y x hω.1 hω.2, ← full_cluster_eq_wired q.1 q.2 A B x y y hω.1 hω.2]
  have hright (q : Sample) : F (S q) = pairScore
        (⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a)
        (⋃ b ∈ B, cluster (seedConfig B (seedConfig A q.1 q.2) q.2) b) := by
    simp only [F, S]
    rw [merged_eq_cluster A B q.1 q.2 hx, merged_eq_cluster B A q.1 q.2 hy, ← seedConfig_comm A B hAB q.1 q.2]
  rw [hleft] at hlin
  simp_rw [hright] at hlin
  exact hlin
end Auxiliary59
end Z6
end
