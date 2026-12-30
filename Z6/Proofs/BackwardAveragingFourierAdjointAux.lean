/-
Parts of this file are adapted, with changes, from:
* PercLib/Probability/DeterministicModification.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
* lean/Z6/Bootstrap/EntryVolumeTransportJointExterior.lean (perclib_research)
  Authors: Tom Hutchcroft and Yujin H. Kim.
* lean/Z6/Bootstrap/EntryVolumeTransportRefinement.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Bootstrap/EntryVolumeTransportWiring.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Combinatorics.PivotalMonotone

/-! # Backward cluster transport -/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6

namespace Auxiliary118

abbrev Site := Fin 6 → ℤ
abbrev Shape := {A : Finset Site // A.Nonempty}
abbrev Sample := (Bond → Bool) × (Bond → Bool)
abbrev shift (A : Shape) (z : Site) : Shape :=
  ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
abbrev coupling (L : ℕ) (s t : ℝ≥0) :=
  (percolationMeasure L s).prod (percolationMeasure L (t - s))
abbrev present (q : Sample) (e : Bond) := q.1 e || q.2 e
abbrev occurs (A : Shape) (ω : Bond → Bool) :=
  ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
abbrev event (A D : Shape) : Set Sample :=
  {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}
abbrev p (L : ℕ) (t : ℝ≥0) (A : Shape) :=
  percolationMeasure L t {ω | occurs A ω}
abbrev j (L : ℕ) (s t : ℝ≥0) (A D : Shape) :=
  coupling L s t (event A D)
abbrev n (A : Shape) : ℝ≥0∞ := A.1.card
abbrev m (L : ℕ) (t : ℝ≥0) (A : Shape) :=
  n A * n A * p L t A / susceptibility L t
abbrev joint (L : ℕ) (s t : ℝ≥0) (A D : Shape) :=
  n A * n D * j L s t A D / susceptibility L t

theorem occurs_iff {A : Shape} {x : Site} (hx : x ∈ A.1) (ω : Bond → Bool) :
    occurs A ω ↔ cluster ω x = (A.1 : Set Site) := by
  constructor
  · rintro ⟨u, _, hu⟩
    have h : x ∈ cluster ω u := hu.symm ▸ hx
    exact (cluster_eq_of_mem h).trans hu
  · exact fun h => ⟨x, hx, h⟩

private theorem measurable_occurs (A : Shape) : MeasurableSet {ω | occurs A ω} := by
  obtain ⟨x, hx⟩ := A.2
  simpa only [occurs_iff hx] using measurableSet_cluster_eq x (A.1 : Set Site)

theorem coe_shift (A : Shape) (z : Site) :
    ((shift A z).1 : Set Site) = (· + z) '' (A.1 : Set Site) := by
  ext x
  simp

theorem mem_shift_iff (A : Shape) (x z : Site) :
    x + z ∈ (shift A z).1 ↔ x ∈ A.1 := by
  change x + z ∈ ((shift A z).1 : Set Site) ↔ _
  rw [coe_shift, Set.image_add_right]
  simp

theorem shift_add (A : Shape) (x y : Site) : shift (shift A x) y = shift A (x + y) := by
  apply Subtype.ext
  apply Finset.coe_inj.mp
  rw [coe_shift, coe_shift, coe_shift, Set.image_image]
  simp only [add_assoc]

theorem shift_zero (A : Shape) : shift A 0 = A := by
  apply Subtype.ext
  apply Finset.coe_inj.mp
  simp

private theorem occurs_shift (A : Shape) (z : Site) (ω : Bond → Bool) :
    occurs (shift A z) (shiftConfig z ω) ↔ occurs A ω := by
  obtain ⟨x, hx⟩ := A.2
  rw [occurs_iff (mem_shift_iff A x z |>.mpr hx), occurs_iff hx, cluster_shiftConfig, coe_shift]
  exact (Equiv.addRight z).injective.injOn.image_eq_image_iff (Set.subset_univ _) (Set.subset_univ _)

private theorem measurable_present : Measurable present :=
  measurable_pi_iff.mpr fun e => by
    change Measurable ((fun b : Bool × Bool => b.1 || b.2) ∘ fun q : Sample => (q.1 e, q.2 e))
    exact (measurable_of_finite _).comp
      (((measurable_pi_apply e).comp measurable_fst).prodMk
        ((measurable_pi_apply e).comp measurable_snd))

private theorem map_present (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    (coupling L s t).map present = percolationMeasure L t := by
  let U := fun q : PercLib.Percolation.Bond.Config Site × PercLib.Percolation.Bond.Config Site =>
    q.1 ∪ q.2
  have hU : Measurable U := measurable_fst.union measurable_snd
  simp only [coupling, Bridge.percolationMeasure_eq_map, Measure.map_prod_map _ _
    Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig]
  rw [Measure.map_map measurable_present
    (Bridge.measurable_toBondConfig.prodMap Bridge.measurable_toBondConfig)]
  rw [show present ∘ Prod.map Bridge.toBondConfig Bridge.toBondConfig = Bridge.toBondConfig ∘ U by
    funext q e
    apply Bool.eq_iff_iff.mpr
    simp [present, U, Bridge.toBondConfig_apply]]
  rw [← Measure.map_map Bridge.measurable_toBondConfig hU,
    ← PercLib.Percolation.Bond.law_intensityProfile_add, add_tsub_cancel_of_le hst]

private theorem measurable_event (A D : Shape) : MeasurableSet (event A D) := by
  exact ((measurable_occurs A).preimage measurable_present).inter
    (((measurable_occurs D).preimage measurable_fst).inter (MeasurableSet.const _))

private theorem first_le (q : Sample) : q.1 ≤ present q := fun e =>
  Bool.le_iff_imp.mpr fun h => by simp [present, h]

theorem j_le (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (A D : Shape) :
    j L s t A D ≤ p L t A := by
  unfold p
  rw [← map_present L hst, Measure.map_apply measurable_present (measurable_occurs A)]
  exact measure_mono fun _ hx => hx.1

theorem p_shift (L : ℕ) (t : ℝ≥0) (A : Shape) (z : Site) :
    p L t (shift A z) = p L t A := by
  unfold p
  conv_lhs => rw [← map_shiftConfig_percolationMeasure L t z,
    Measure.map_apply (shiftConfig z).measurable (measurable_occurs _)]
  congr 1
  ext ω
  exact occurs_shift A z ω

private theorem j_shift (L : ℕ) (s t : ℝ≥0) (A D : Shape) (z : Site) :
    j L s t (shift A z) (shift D z) = j L s t A D := by
  let F := Prod.map (shiftConfig z) (shiftConfig z)
  have hm : Measurable F := (shiftConfig z).measurable.prodMap (shiftConfig z).measurable
  have hmap : (coupling L s t).map F = coupling L s t := by
    unfold F
    rw [← Measure.map_prod_map _ _ (shiftConfig z).measurable (shiftConfig z).measurable]
    simp only [coupling, map_shiftConfig_percolationMeasure]
  change coupling L s t (event (shift A z) (shift D z)) = _
  rw [← hmap, Measure.map_apply hm (measurable_event _ _)]
  congr 1
  ext q
  have hF : present (F q) = shiftConfig z (present q) := by
    funext e
    obtain ⟨e, rfl⟩ := (bondTranslate z).surjective e
    simp [F, present, shiftConfig_apply_bondTranslate]
  have hs : (shift D z).1 ⊆ (shift A z).1 ↔ D.1 ⊆ A.1 := by
    constructor
    · intro h x hx
      exact (mem_shift_iff A x z).mp (h ((mem_shift_iff D x z).mpr hx))
    · intro h x hx
      obtain ⟨x, rfl⟩ := (Equiv.addRight z).surjective x
      exact (mem_shift_iff A x z).mpr (h ((mem_shift_iff D x z).mp hx))
  change (occurs (shift A z) (present (F q)) ∧ occurs (shift D z) (shiftConfig z q.1) ∧
    (shift D z).1 ⊆ (shift A z).1) ↔ _
  rw [hF, occurs_shift, occurs_shift, hs]
  rfl

theorem joint_shift (L : ℕ) (s t : ℝ≥0) (A D : Shape) (z : Site) :
    joint L s t (shift A z) (shift D z) = joint L s t A D := by
  unfold joint
  rw [j_shift]
  simp only [n, Finset.card_map]

open Set

private theorem seed_measurable (A : Finset Site) :
    Measurable fun q : Sample => seedConfig A q.1 q.2 := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst

private theorem later_measurable (A : Finset Site) : Measurable (Auxiliary52.later A) := by
  classical
  apply Measurable.of_mem
  intro v
  simp only [Auxiliary52.later, Set.mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp
      ((Bridge.measurable_cluster a).comp (seed_measurable A))))

private theorem measurable_mass : Measurable Auxiliary52.mass := Bridge.measurable_coe_encard

open PercLib.Percolation.Bond (Config law openGraph intensityProfile intensityProfile_add)
open PercLib.Probability (prodBernoulli prodBernoulli_eq_map prodBernoulli_prod_map_union)
open ProbabilityTheory (bernoulliMeasure map_bernoulliMeasure)
open scoped unitInterval Classical

private abbrev Edge := Sym2 Site
private abbrev Cfg := Config Site
private noncomputable abbrev prof (L : ℕ) := intensityProfile (Bridge.boxKernel L)
private abbrev K := PercLib.Percolation.Bond.cluster (V := Site)

-- Copyright (c) 2026 PercLib contributors.
private theorem mask_law (q : Edge → unitInterval) (E : Set Edge) :
    (prodBernoulli q).map (· ∩ E) = prodBernoulli (fun e => if e ∈ E then q e else 0) := by
  classical
  let f : Edge → Prop → Prop := fun e b => b ∧ e ∈ E
  have hf : ∀ e, Measurable (f e) := fun _ => measurable_from_top
  have hS : Measurable (fun p : Edge → Prop => {e | p e}) :=
    MeasurableEquiv.setOfPred.measurable
  rw [prodBernoulli_eq_map, Measure.map_map (by fun_prop) hS, prodBernoulli_eq_map]
  change (Measure.infinitePi fun e => bernoulliMeasure True False (q e)).map
    ((fun p : Edge → Prop => {e | p e}) ∘ (fun p e => f e (p e))) = _
  rw [← Measure.map_map hS (by fun_prop), Measure.infinitePi_map_pi _ hf]
  congr 1
  congr 1
  funext e
  rw [map_bernoulliMeasure]
  by_cases he : e ∈ E <;> simp [f, he]

private theorem force_law (q : Edge → unitInterval) (E : Set Edge) :
    (prodBernoulli q).map (· ∪ E) = prodBernoulli (fun e => if e ∈ E then 1 else q e) := by
  classical
  let f : Edge → Prop → Prop := fun e b => b ∨ e ∈ E
  have hf : ∀ e, Measurable (f e) := fun _ => measurable_from_top
  have hS : Measurable (fun p : Edge → Prop => {e | p e}) :=
    MeasurableEquiv.setOfPred.measurable
  rw [prodBernoulli_eq_map, Measure.map_map (by fun_prop) hS, prodBernoulli_eq_map]
  change (Measure.infinitePi fun e => bernoulliMeasure True False (q e)).map
    ((fun p : Edge → Prop => {e | p e}) ∘ (fun p e => f e (p e))) = _
  rw [← Measure.map_map hS (by fun_prop), Measure.infinitePi_map_pi _ hf]
  congr 1
  congr 1
  funext e
  rw [map_bernoulliMeasure]
  by_cases he : e ∈ E <;> simp [f, he]

private def inner (A : Finset Site) : Set Edge := {e | ∀ z ∈ e, z ∈ A}
private def outer (A : Finset Site) : Set Edge := {e | ∀ z ∈ e, z ∉ A}

private noncomputable def wiredProfile (A : Finset Site) (q r : Edge → unitInterval)
    (e : Edge) : unitInterval := if e ∈ inner A then 1 else if e ∈ outer A then q e else r e

private def wire (A : Finset Site) (p : Cfg × Cfg) : Cfg :=
  (p.1 ∩ outer A ∪ p.2 ∩ (outer A)ᶜ) ∪ inner A

private theorem meas_wire (A : Finset Site) : Measurable (wire A) := by
  unfold wire
  fun_prop

private theorem map_wire (A : Finset Site) (q r : Edge → unitInterval) :
    ((law q).prod (law r)).map (wire A) = law (wiredProfile A q r) := by
  classical
  let O := outer A
  let mask : Cfg × Cfg → Cfg × Cfg := Prod.map (· ∩ O) (· ∩ Oᶜ)
  let merge := fun p : Cfg × Cfg => p.1 ∪ p.2
  have hm : Measurable mask := by dsimp [mask]; fun_prop
  have hu : Measurable merge := measurable_fst.union measurable_snd
  change ((prodBernoulli q).prod (prodBernoulli r)).map
    ((· ∪ inner A) ∘ merge ∘ mask) = _
  rw [← Measure.map_map (by fun_prop) (hu.comp hm), ← Measure.map_map hu hm]
  unfold mask
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), mask_law,
    mask_law, prodBernoulli_prod_map_union, force_law]
  congr 1
  funext e
  by_cases hi : e ∈ inner A <;> by_cases ho : e ∈ O <;>
    simp [wiredProfile, hi, show outer A = O from rfl, ho]

private theorem bond_wire (A : Finset Site) (p : Cfg × Cfg) :
    seedConfig A (Bridge.toBondConfig p.1) (Bridge.toBondConfig p.2) =
      Bridge.toBondConfig (wire A p) := by
  classical
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [seedConfig, Bridge.toBondConfig_apply, wire, mem_union, mem_inter_iff,
    mem_compl_iff, inner, outer, mem_ofPred_eq]
  split_ifs with h i
  · exact iff_of_true rfl (Or.inr i)
  · have hn : ¬ ∀ z ∈ e.val, z ∉ A := by obtain ⟨a, ha, he⟩ := h; exact fun k => k a he ha
    simp [hn, i, Bridge.toBondConfig_apply]
  · have ho : ∀ z ∈ e.val, z ∉ A := fun z hz ha => h ⟨z, ha, hz⟩
    have hi : ¬ ∀ z ∈ e.val, z ∈ A := by
      have hex (k : Edge) : ∃ z, z ∈ k := by
        induction k using Sym2.ind with
        | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
      obtain ⟨z, hz⟩ := hex e.val
      exact fun k => ho z hz (k z hz)
    rw [Bridge.toBondConfig_apply]
    exact ⟨fun he => Or.inl (Or.inl ⟨he, ho⟩),
      fun h => h.elim (fun h => h.elim And.left (fun h => (h.2 ho).elim))
        (fun h => (hi h).elim)⟩

private theorem seed_subset_wire {A : Finset Site} {x : Site} (hx : x ∈ A) (p : Cfg × Cfg) :
    (A : Set Site) ⊆ K (wire A p) x := by
  intro z hz
  by_cases he : x = z
  · subst z; exact SimpleGraph.Reachable.refl x
  apply SimpleGraph.Adj.reachable
  exact (PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2
    ⟨Or.inr (Sym2.forall_mem_pair.mpr ⟨hx, hz⟩), he⟩

private theorem later_wire {A : Finset Site} {x : Site} (hx : x ∈ A) (p : Cfg × Cfg) :
    Auxiliary52.later A (Bridge.toBondConfig p.1, Bridge.toBondConfig p.2) = K (wire A p) x := by
  ext v
  simp only [Auxiliary52.later, bond_wire A p, Bridge.cluster_toBondConfig, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, hv⟩
    exact (show (openGraph _).Reachable x a from seed_subset_wire hx p ha).trans hv
  · exact fun hv => ⟨x, hx, hv⟩

private theorem map_later (L : ℕ) (b c : ℝ≥0) {A : Finset Site} {x : Site} (hx : x ∈ A) :
    Auxiliary52.shapes L b c A =
      (law (wiredProfile A (prof L c) (prof L (c - b)))).map (fun ω => K ω x) := by
  simp only [Auxiliary52.shapes, Auxiliary52.seedLaw, Bridge.percolationMeasure_eq_map]
  rw [Measure.map_prod_map _ _ Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig,
    Measure.map_map (later_measurable A) (Bridge.measurable_toBondConfig.prodMap
      Bridge.measurable_toBondConfig), ← map_wire, Measure.map_map
      (PercLib.Percolation.Bond.measurable_cluster _) (meas_wire _)]
  congr 1
  exact funext (later_wire hx)

private theorem mass_inner_le {A : Finset Site} {x : Site} (hx : x ∈ A) (ω : Cfg) :
    Auxiliary52.mass (K (ω ∪ inner A) x) ≤ ∑ z ∈ A, Auxiliary52.mass (K ω z) := by
  have hsub : K (ω ∪ inner A) x ⊆ ⋃ a ∈ A, K ω a := by
    intro v hv
    simp only [mem_iUnion, exists_prop]
    change (openGraph (ω ∪ inner A)).Reachable x v at hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ⟨x, hx, SimpleGraph.Reachable.refl x⟩
    | @tail u v _ he ih =>
      obtain ⟨he, huv⟩ := (PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).1 he
      rcases he with he | he
      · obtain ⟨a, ha, hu⟩ := ih
        exact ⟨a, ha, (show (openGraph ω).Reachable a u from hu).trans
          ((PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2 ⟨he, huv⟩).reachable⟩
      · exact ⟨v, (Sym2.forall_mem_pair.mp he).2, SimpleGraph.Reachable.refl v⟩
  have h := ENat.toENNReal_mono ((Set.encard_le_encard hsub).trans (A.set_encard_biUnion_le (K ω)))
  change _ ≤ ENat.toENNRealRingHom _ at h
  rwa [map_sum] at h

private theorem wired_mean_le (L : ℕ) (b c : ℝ≥0)
    {A : Finset Site} {x : Site} (hx : x ∈ A) :
    (∫⁻ ω, Auxiliary52.mass (K ω x) ∂law (wiredProfile A (prof L c) (prof L (c - b)))) ≤ A.card * susceptibility L c := by
  classical
  let q := prof L c
  have hm (z : Site) : Measurable fun ω : Cfg => Auxiliary52.mass (K ω z) :=
    measurable_mass.comp (PercLib.Percolation.Bond.measurable_cluster _)
  have hp : wiredProfile A q (prof L (c - b)) ≤
      fun e => if e ∈ inner A then 1 else q e := by
    intro e
    dsimp [wiredProfile]
    split_ifs <;> first | rfl | exact PercLib.Percolation.Bond.intensityProfile_mono _ (tsub_le_self) e
  have hle := PercLib.Probability.lintegral_prodBernoulli_mono _ _ hp (hm x)
    (fun ω η h => ENat.toENNReal_mono (Set.encard_le_encard
      (show K ω x ⊆ K η x from fun z hz => (show (openGraph ω).Reachable x z from hz).mono
        (PercLib.Percolation.Bond.openGraph_mono h))))
  refine hle.trans ?_
  rw [← force_law, lintegral_map (hm x) (by fun_prop)]
  refine (lintegral_mono (mass_inner_le hx)).trans ?_
  rw [lintegral_finsetSum _ fun a _ => hm a]
  have hh (a : Site) :
      (∫⁻ ω, Auxiliary52.mass (K ω a) ∂law (prof L c)) = susceptibility L c := by
    change PercLib.Percolation.Bond.chi (prof L c) a = _
    rw [PercLib.Percolation.Bond.chi_eq_of_transitive _ (Bridge.boxKernel_transitive L) c a 0,
      ← Bridge.susceptibility_eq_chi]
  exact le_of_eq ((Finset.sum_congr rfl (fun a _ => hh a)).trans
    (by simp only [Finset.sum_const, nsmul_eq_mul]))

private theorem ae_wired_finite (L : ℕ) (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} {x : Site} (hx : x ∈ A) :
    ∀ᵐ ω ∂law (wiredProfile A (prof L c) (prof L (c - b))), (K ω x).Finite := by
  filter_upwards [ae_lt_top (measurable_mass.comp (PercLib.Percolation.Bond.measurable_cluster x))
    (lt_of_le_of_lt (wired_mean_le L b c hx)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (susceptibility_lt_top hc))).ne] with ω h
  apply Set.encard_ne_top_iff.mp
  exact fun ht => h.ne (by change ((K ω x).encard : ℝ≥0∞) = ⊤; rw [ht]; rfl)

private def hybrid (B : Finset Site) (p : Cfg × Cfg) : Cfg :=
  (p.1 ∩ outer B ∪ p.2) ∪ inner B

private theorem meas_hybrid (B : Finset Site) : Measurable (hybrid B) := by
  unfold hybrid
  fun_prop

private theorem map_hybrid (L : ℕ) {l t : ℝ≥0} (hlt : l ≤ t) (B : Finset Site)
    (q : Edge → unitInterval) (hq : ∀ e ∈ outer B, q e = prof L l e) :
    ((law q).prod (law (prof L (t - l)))).map (hybrid B) =
      law (wiredProfile B (prof L t) (prof L (t - l))) := by
  classical
  let mask : Cfg × Cfg → Cfg × Cfg := Prod.map (· ∩ outer B) id
  let merge := fun p : Cfg × Cfg => p.1 ∪ p.2
  have hm : Measurable mask := by dsimp [mask]; fun_prop
  have hu : Measurable merge := measurable_fst.union measurable_snd
  change ((prodBernoulli q).prod (prodBernoulli (prof L (t - l)))).map
    ((· ∪ inner B) ∘ merge ∘ mask) = _
  rw [← Measure.map_map (by fun_prop) (hu.comp hm), ← Measure.map_map hu hm]
  unfold mask
  rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    mask_law, prodBernoulli_prod_map_union, force_law]
  congr 1
  funext e
  by_cases hi : e ∈ inner B
  · simp [wiredProfile, hi]
  by_cases ho : e ∈ outer B
  · simp only [wiredProfile, hi, ho, ↓reduceIte, hq e ho]
    rw [← intensityProfile_add, add_tsub_cancel_of_le hlt]
  · simp [wiredProfile, hi, ho]

private theorem cluster_hybrid (B : Finset Site) (p : Cfg × Cfg) (x : Site)
    (hB : K p.1 x = B) : K (p.1 ∪ p.2) x = K (hybrid B p) x := by
  have hr (z : Site) (hz : z ∈ B) : (openGraph p.1).Reachable x z := by
    change z ∈ K p.1 x
    rwa [hB]
  have hold : openGraph (p.1 ∪ p.2) ≤ openGraph (hybrid B p) := by
    intro u v he
    obtain ⟨he, huv⟩ := (PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).1 he
    apply (PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2
    refine ⟨?_, huv⟩
    rcases he with he | he
    · have hadj := ((PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2 ⟨he, huv⟩).reachable
      have same : u ∈ B ↔ v ∈ B := by
        change u ∈ (B : Set Site) ↔ v ∈ (B : Set Site)
        rw [← hB]
        exact ⟨fun hu => (show (openGraph p.1).Reachable x u from hu).trans hadj,
          fun hv => (show (openGraph p.1).Reachable x v from hv).trans hadj.symm⟩
      by_cases hu : u ∈ B
      · exact Or.inr (Sym2.forall_mem_pair.mpr ⟨hu, same.mp hu⟩)
      · exact Or.inl (Or.inl ⟨he, Sym2.forall_mem_pair.mpr ⟨hu, mt same.mpr hu⟩⟩)
    · exact Or.inl (Or.inr he)
  apply Set.Subset.antisymm
  · exact fun _ hv => (show (openGraph _).Reachable x _ from hv).mono hold
  · intro v hv
    have h := (SimpleGraph.reachable_iff_reflTransGen ..).1 hv
    change (openGraph (p.1 ∪ p.2)).Reachable x v
    clear hv
    induction h with
    | refl => exact .rfl
    | tail _ he ih =>
      apply ih.trans
      obtain ⟨he, huv⟩ := (PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).1 he
      rcases he with (⟨hω, _⟩ | hη) | hi
      · exact ((PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2 ⟨Or.inl hω, huv⟩).reachable
      · exact ((PercLib.Percolation.Bond.openGraph_adj_iff _ _ _).2 ⟨Or.inr hη, huv⟩).reachable
      · obtain ⟨hu, hv⟩ := Sym2.forall_mem_pair.mp hi
        exact ((hr _ hu).symm.trans (hr _ hv)).mono
          (PercLib.Percolation.Bond.openGraph_mono subset_union_left)

private abbrev atom (x : Site) (B : Finset Site) : Set Cfg := {ω | K ω x = B}

private theorem atom_meas (x : Site) (B : Finset Site) : MeasurableSet (atom x B) :=
  (PercLib.Percolation.Bond.measurable_cluster x) (measurableSet_singleton _)

private theorem joint_atom_hybrid (q r : Edge → unitInterval) (x : Site)
    (B : Finset Site) (hx : x ∈ B) {E : Set Cfg} (hE : MeasurableSet E) :
    (law q).prod (law r) (Prod.fst ⁻¹' atom x B ∩ hybrid B ⁻¹' E) =
      law q (atom x B) * (law q).prod (law r) (hybrid B ⁻¹' E) := by
  have hF := hE.preimage (meas_hybrid B)
  rw [Measure.prod_apply_symm (((atom_meas x B).preimage measurable_fst).inter hF),
    Measure.prod_apply_symm hF, ← lintegral_const_mul _ (measurable_measure_prodMk_right hF)]
  refine lintegral_congr fun η => ?_
  let T := (fun ω : Cfg => (ω, η)) ⁻¹' (hybrid B ⁻¹' E)
  change law q (atom x B ∩ T) = law q (atom x B) * law q T
  apply PercLib.Percolation.Bond.law_cluster_eq_inter q x B hx
    (hF.preimage (measurable_id.prodMk measurable_const))
  intro ω ω' ha
  have hout : ω ∩ outer B = ω' ∩ outer B := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases he : s(u,v) ∈ outer B
      · obtain ⟨hu, hv⟩ := Sym2.forall_mem_pair.mp he
        simp only [mem_inter_iff, he, and_true, ha _ hu _ hv]
      · simp [he]
  simp only [hybrid, mem_preimage, id_eq, hout]

private theorem j_seed (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (A D : Shape) :
    j L s t A D = p L s D * Auxiliary52.shapes L s t D.1 {(A.1 : Set Site)} := by
  obtain ⟨x, hx⟩ := D.2
  let T := (Prod.fst ⁻¹' atom x D.1) ∩
    (fun q : Cfg × Cfg => K (q.1 ∪ q.2) x) ⁻¹' {(A.1 : Set Site)}
  let B := atom x A.1
  have hB : MeasurableSet B := atom_meas _ _
  have heq : (Prod.map Bridge.toBondConfig Bridge.toBondConfig) ⁻¹' event A D = T := by
    ext q
    have hUnion : present (Prod.map Bridge.toBondConfig Bridge.toBondConfig q) =
        Bridge.toBondConfig (q.1 ∪ q.2) := by
      funext e
      apply Bool.eq_iff_iff.mpr
      simp [present, Bridge.toBondConfig_apply]
    change (occurs A (present _) ∧ occurs D (Bridge.toBondConfig q.1) ∧ D.1 ⊆ A.1) ↔
      K q.1 x = (D.1 : Set Site) ∧ K (q.1 ∪ q.2) x = (A.1 : Set Site)
    rw [hUnion, occurs_iff hx, Bridge.cluster_toBondConfig]
    constructor
    · rintro ⟨hA, hD, hsub⟩
      exact ⟨hD, (Bridge.cluster_toBondConfig _ _).symm.trans
        ((occurs_iff (hsub hx) _).mp hA)⟩
    · rintro ⟨hD, hA⟩
      have hxA : x ∈ (A.1 : Set Site) := hA ▸ PercLib.Percolation.Bond.mem_cluster_self _ _
      refine ⟨(occurs_iff hxA _).mpr ((Bridge.cluster_toBondConfig _ _).trans hA), hD, ?_⟩
      intro y hy
      have hy' : y ∈ K q.1 x := hD.symm ▸ hy
      have this : (openGraph (q.1 ∪ q.2)).Reachable x y :=
        (show (openGraph q.1).Reachable x y from hy').mono
        (PercLib.Percolation.Bond.openGraph_mono subset_union_left)
      exact show y ∈ (A.1 : Set Site) from hA ▸ this
  have hT : T = Prod.fst ⁻¹' atom x D.1 ∩ hybrid D.1 ⁻¹' B := by
    ext q
    refine and_congr_right fun h => ?_
    change K (q.1 ∪ q.2) x = _ ↔ K (hybrid D.1 q) x = _
    rw [cluster_hybrid D.1 q x h]
  have hp : p L s D = law (prof L s) (atom x D.1) := by
    have he : Bridge.toBondConfig ⁻¹' {ω | occurs D ω} = atom x D.1 := by
      ext ω
      exact (occurs_iff hx _).trans (by simp only [Bridge.cluster_toBondConfig]; rfl)
    unfold p
    rw [Bridge.percolationMeasure_eq_map, Measure.map_apply Bridge.measurable_toBondConfig
      (measurable_occurs D), he]
  unfold j coupling
  simp only [Bridge.percolationMeasure_eq_map, Measure.map_prod_map _ _
    Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig]
  rw [Measure.map_apply (Bridge.measurable_toBondConfig.prodMap
    Bridge.measurable_toBondConfig) (measurable_event _ _), heq, hT,
    joint_atom_hybrid _ _ _ _ hx hB, hp, ← Measure.map_apply (meas_hybrid _) hB,
    map_hybrid L hst _ _ (fun _ _ => rfl), map_later L s t hx,
    Measure.map_apply (PercLib.Percolation.Bond.measurable_cluster _) (measurableSet_singleton _)]
  rfl

private theorem row_atom (L : ℕ) (s t : ℝ≥0) (D A : Shape) :
    Auxiliary52.row L s t D.1 {(A.1 : Set Site)} =
      Auxiliary52.coef L s t D.1 * n A * Auxiliary52.shapes L s t D.1 {(A.1 : Set Site)} := by
  rw [Auxiliary52.row, smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton]
  simp only [Auxiliary52.mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  ac_rfl

theorem row_lintegral (L : ℕ) (s t : ℝ≥0) (D : Shape)
    (F : Set Site → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ C, F C ∂Auxiliary52.row L s t D.1) = Auxiliary52.posOp L s t F D.1 := by
  rw [Auxiliary52.row, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_mass hF, smul_eq_mul,
    Auxiliary52.shapes, lintegral_map (measurable_mass.mul hF) (later_measurable _)]
  rfl

theorem row_atoms (L : ℕ) (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (D : Shape) : Auxiliary52.row L s t D.1 = Measure.sum fun A : Shape =>
      Auxiliary52.row L s t D.1 {(A.1 : Set Site)} • Measure.dirac (A.1 : Set Site) := by
  obtain ⟨x, hx⟩ := D.2
  have hS : MeasurableSet (⋃ A : Shape, ({(A.1 : Set Site)} : Set (Set Site))) :=
    MeasurableSet.iUnion fun _ => measurableSet_singleton _
  have hAE : ∀ᵐ C ∂Auxiliary52.shapes L s t D.1,
      C ∈ ⋃ A : Shape, ({(A.1 : Set Site)} : Set (Set Site)) := by
    rw [map_later L s t hx]
    apply (ae_map_iff (PercLib.Percolation.Bond.measurable_cluster x).aemeasurable
      (show MeasurableSet {C | C ∈ ⋃ A : Shape, ({(A.1 : Set Site)} : Set (Set Site))} from hS)).mpr
    filter_upwards [ae_wired_finite L s t ht hx] with ω hω
    exact mem_iUnion.mpr ⟨⟨hω.toFinset, ⟨x, hω.mem_toFinset.mpr
      (PercLib.Percolation.Bond.mem_cluster_self _ _)⟩⟩, hω.coe_toFinset.symm⟩
  have hrow : ∀ᵐ C ∂Auxiliary52.row L s t D.1,
      C ∈ ⋃ A : Shape, ({(A.1 : Set Site)} : Set (Set Site)) :=
    hAE.filter_mono ((withDensity_absolutelyContinuous _ _).smul_left (Auxiliary52.coef L s t D.1)).ae_le
  ext S hS'
  let E := fun A : Shape => S ∩ ({(A.1 : Set Site)} : Set (Set Site))
  have hd : Pairwise (fun A B => Disjoint (E A) (E B)) := by
    intro A B hab
    refine Set.disjoint_left.mpr fun C hA hB => hab ?_
    apply Subtype.ext
    exact Finset.coe_inj.mp (hA.2.symm.trans hB.2)
  have hcover : (⋃ A, E A) =ᵐ[Auxiliary52.row L s t D.1] S := by
    filter_upwards [hrow] with C hC
    obtain ⟨A, hA⟩ := mem_iUnion.mp hC
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,
      fun h => mem_iUnion.mpr ⟨A, h, hA⟩⟩
  rw [← measure_congr hcover, measure_iUnion hd (fun A => hS'.inter (measurableSet_singleton _)),
    Measure.sum_apply _ hS']
  refine tsum_congr fun A => ?_
  change _ = Auxiliary52.row L s t D.1 {(A.1 : Set Site)} * (Measure.dirac (A.1 : Set Site)) S
  rw [Measure.dirac_apply' _ hS']
  by_cases h : (A.1 : Set Site) ∈ S
  · simp [E, h]
  · simp [E, h, Set.inter_singleton_of_notMem h]

theorem row_le (L : ℕ) (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (D : Shape) : Auxiliary52.row L s t D.1 Set.univ ≤ susceptibility L s := by
  obtain ⟨x, hx⟩ := D.2
  rw [Auxiliary52.row, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, map_later L s t hx,
    lintegral_map measurable_mass (PercLib.Percolation.Bond.measurable_cluster _)]
  refine (mul_le_mul_right (wired_mean_le L s t hx) _).trans_eq ?_
  rw [Auxiliary52.coef, mul_comm (n D), ENNReal.div_mul_cancel]
  · exact mul_ne_zero (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
      (by exact_mod_cast D.2.card_pos.ne')
  · exact ENNReal.mul_ne_top (susceptibility_lt_top ht).ne (ENNReal.natCast_ne_top _)

abbrev subs (A : Shape) : Finset Shape := A.1.powerset.subtype Finset.Nonempty

theorem mem_subs (A D : Shape) : D ∈ subs A ↔ D.1 ⊆ A.1 :=
  Finset.mem_subtype.trans Finset.mem_powerset

theorem j_zero_of_not_subset (L : ℕ) (s t : ℝ≥0) (A D : Shape) (h : ¬ D.1 ⊆ A.1) :
    j L s t A D = 0 := by simp [j, event, h]

private theorem partition_point (A : Shape) (q : Sample) (u : Site) {E : Type*}
    [AddCommMonoid E] (c : E) :
    (∑ D ∈ subs A, if q ∈ event A D ∧ u ∈ D.1 then c else 0) =
      if occurs A (present q) ∧ u ∈ A.1 then c else 0 := by
  by_cases h : occurs A (present q) ∧ u ∈ A.1
  · have hu := (occurs_iff h.2 _).mp h.1
    have hs : cluster q.1 u ⊆ (A.1 : Set Site) := hu ▸ cluster_mono (first_le q) u
    have hf := A.1.finite_toSet.subset hs
    let D : Shape := ⟨hf.toFinset, ⟨u, hf.mem_toFinset.mpr (mem_cluster_self _ _)⟩⟩
    have hD : cluster q.1 u = (D.1 : Set Site) := hf.coe_toFinset.symm
    have hsub : D.1 ⊆ A.1 := fun v hv => hs (hf.mem_toFinset.mp hv)
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem D ((mem_subs _ _).mpr hsub)]
    · have huD : u ∈ D.1 := hf.mem_toFinset.mpr (mem_cluster_self _ _)
      exact ite_eq_left ⟨⟨h.1, ⟨u, huD, hD⟩, hsub⟩, huD⟩
    · intro B _ hne
      apply ite_eq_right
      intro hB
      exact hne (Subtype.ext (Finset.coe_inj.mp (((occurs_iff hB.2 _).mp hB.1.2.1).symm.trans hD)))
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro D hD
    exact ite_eq_right fun hd => h ⟨hd.1.1, (mem_subs _ _).mp hD hd.2⟩

private theorem partition_sum (A : Shape) (q : Sample) {E : Type*} [AddCommMonoid E]
    (v : Site → E) :
    (∑ D ∈ subs A, if q ∈ event A D then ∑ u ∈ D.1, v u else 0) =
      if occurs A (present q) then ∑ u ∈ A.1, v u else 0 := by
  have he (D : Shape) (hD : D ∈ subs A) :
      (if q ∈ event A D then ∑ u ∈ D.1, v u else 0) =
        ∑ u ∈ A.1, if q ∈ event A D ∧ u ∈ D.1 then v u else 0 := by
    by_cases hq : q ∈ event A D
    · simp only [hq, true_and, ↓reduceIte, ← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun hu => ⟨(mem_subs _ _).mp hD hu, hu⟩, And.right⟩
    · simp [hq]
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  simp_rw [partition_point]
  by_cases hA : occurs A (present q)
  · rw [ite_eq_left hA]
    exact Finset.sum_congr rfl fun u hu => ite_eq_left ⟨hA, hu⟩
  · simp [hA]

theorem partition_expectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (A : Shape) (v : Site → E) :
    (∑ D ∈ subs A, (j L s t A D).toReal • ∑ u ∈ D.1, v u) =
      (p L t A).toReal • ∑ u ∈ A.1, v u := by
  let F := fun D : Shape => (event A D).indicator fun _ : Sample => ∑ u ∈ D.1, v u
  let S := {q : Sample | occurs A (present q)}
  have hS : MeasurableSet S := (measurable_occurs A).preimage measurable_present
  have hp : p L t A = coupling L s t S := by
    unfold p
    rw [← map_present L hst, Measure.map_apply measurable_present (measurable_occurs A)]
    rfl
  have hF (D : Shape) : (j L s t A D).toReal • (∑ u ∈ D.1, v u) =
      ∫ q, F D q ∂coupling L s t := (integral_indicator_const _ (measurable_event A D)).symm
  simp_rw [hF, hp, ← measureReal_def]
  rw [← integral_finsetSum _ (fun D _ => (integrable_const _).indicator (measurable_event A D)),
    ← integral_indicator_const _ hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    simpa only [F, Set.indicator_apply, S, Set.mem_ofPred_eq] using partition_sum A q v

theorem chi_ne_zero (L : ℕ) (t : ℝ≥0) : susceptibility L t ≠ 0 :=
  (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'

theorem n_ne_zero (A : Shape) : n A ≠ 0 := by
  exact_mod_cast A.2.card_pos.ne'

theorem m_finite (L : ℕ) (t : ℝ≥0) (A : Shape) : m L t A ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    (measure_ne_top _ _)) (chi_ne_zero L t)

theorem joint_finite (L : ℕ) (s t : ℝ≥0) (A D : Shape) : joint L s t A D ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
    (measure_ne_top _ _)) (chi_ne_zero L t)

theorem joint_eq_row (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A D : Shape) :
    joint L s t A D = m L s D * Auxiliary52.row L s t D.1 {(A.1 : Set Site)} := by
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  rw [row_atom]
  unfold joint m Auxiliary52.coef
  rw [j_seed L hst, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (chi_ne_zero L t)) (Or.inr (n_ne_zero D))]
  symm
  calc
    _ = (n A * n D * (p L s D * Auxiliary52.shapes L s t D.1 {(A.1 : Set Site)}) *
        (susceptibility L t)⁻¹) *
        (n D * (n D)⁻¹) * ((susceptibility L s)⁻¹ * susceptibility L s) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (n_ne_zero D) (ENNReal.natCast_ne_top _),
      ENNReal.inv_mul_cancel (chi_ne_zero L s) (susceptibility_lt_top hs).ne, mul_one, mul_one]

theorem joint_sum_present (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t) (A : Shape) :
    (∑' D, joint L s t A D) = m L t A := by
  rw [tsum_eq_sum (s := subs A) (fun D hD => by
    unfold joint
    simp [j_zero_of_not_subset L s t A D (fun h => hD ((mem_subs _ _).mpr h))])]
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr
    (fun D _ => joint_finite L s t A D)) (m_finite L t A)).mp
  rw [ENNReal.toReal_sum (fun D _ => joint_finite L s t A D)]
  have h := partition_expectation L hst A (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul] at h
  unfold joint m
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, n, ENNReal.toReal_natCast]
  calc
    _ = (A.1.card : ℝ) * (∑ D ∈ subs A, (j L s t A D).toReal * D.1.card) /
        (susceptibility L t).toReal := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h]; ring

theorem joint_sum_earlier_le (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (D : Shape) :
    (∑' A, joint L s t A D) ≤ m L s D * susceptibility L s := by
  simp_rw [joint_eq_row L hst ht]
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  have h := congrArg (fun μ : Measure (Set Site) => μ Set.univ) (row_atoms L s t ht D)
  simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at h
  exact h.symm.le.trans (row_le L s t ht D)

end Auxiliary118
end Z6
