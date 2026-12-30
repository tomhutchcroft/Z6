/-
Parts of this file are adapted, with changes, from:
* PercLib/Probability/DeterministicModification.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
* lean/Z6/Bootstrap/EntryVolumeTransportJointExterior.lean (perclib_research)
  Authors: Tom Hutchcroft and Yujin H. Kim.
* lean/Z6/Bootstrap/EntryVolumeTransportWiring.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw

/-! # Future volume of a finite seed -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary52

abbrev Site := Fin 6 → ℤ
abbrev Sample := (Bond → Bool) × (Bond → Bool)

noncomputable abbrev seedLaw (L : ℕ) (b c : ℝ≥0) :=
  (percolationMeasure L c).prod (percolationMeasure L (c - b))

@[expose] noncomputable def later (A : Finset Site) (q : Sample) : Set Site :=
  ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a

private theorem seed_measurable (A : Finset Site) :
    Measurable fun q : Sample => seedConfig A q.1 q.2 := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  unfold seedConfig
  split_ifs
  · exact measurable_const
  · exact (measurable_pi_apply e).comp measurable_snd
  · exact (measurable_pi_apply e).comp measurable_fst

private theorem later_measurable (A : Finset Site) : Measurable (later A) := by
  classical
  apply Measurable.of_mem
  intro v
  simp only [later, Set.mem_iUnion, exists_prop]
  apply measurableSet_setOfPred.mp
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => (MeasurableSet.const _).inter
    (Measurable.setOf ((measurable_set_mem v).comp
      ((Bridge.measurable_cluster a).comp (seed_measurable A))))

noncomputable abbrev mass (C : Set Site) := (C.encard : ℝ≥0∞)

private theorem measurable_mass : Measurable mass := Bridge.measurable_coe_encard

noncomputable abbrev posOp (L : ℕ) (b c : ℝ≥0)
    (f : Set Site → ℝ≥0∞) (A : Finset Site) :=
  susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞)) *
    ∫⁻ q, mass (later A q) * f (later A q) ∂seedLaw L b c

private theorem mass_integral (L : ℕ) (b c : ℝ≥0) (A : Finset Site) :
    ∫⁻ q, mass (later A q) ∂seedLaw L b c = ∑' v, futureJoinProb L b c A v := by
  classical
  have hm (v : Site) : MeasurableSet {q | v ∈ later A q} :=
    Measurable.setOf ((measurable_set_mem v).comp (later_measurable A))
  have h (q : Sample) : mass (later A q) = ∑' v, if v ∈ later A q then 1 else 0 := by
    rw [mass, ← ENNReal.tsum_set_one, tsum_subtype (later A q) fun _ => (1 : ℝ≥0∞)]
    simp only [Set.indicator_apply]
  simp_rw [h]
  rw [lintegral_tsum (fun v => (Measurable.ite (hm v) measurable_const measurable_const).aemeasurable)]
  apply tsum_congr
  intro v
  change (∫⁻ q, {q | v ∈ later A q}.indicator (fun _ => 1) q ∂_) = _
  rw [lintegral_indicator (hm v), setLIntegral_one]
  congr 1
  ext q
  simp [later]

theorem posOp_one (L : ℕ) (b c : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) :
    posOp L b c 1 A = seedSpatialMoment L b c 0 A := by
  classical
  have hc : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp only [posOp, Pi.one_apply, mul_one, mass_integral, seedSpatialMoment, pow_zero,
    ENNReal.ofReal_one, one_mul, Finset.sum_const, nsmul_eq_mul, pow_two]
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv, ENNReal.mul_inv,
    ENNReal.mul_inv] <;> try simp [hc, (zero_lt_one.trans_le (one_le_susceptibility L c)).ne']
  calc _ = susceptibility L b * (susceptibility L c)⁻¹ * (A.card : ℝ≥0∞)⁻¹ *
      ((A.card : ℝ≥0∞)⁻¹ * A.card) * ∑' v, futureJoinProb L b c A v := by
        rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)]
        ac_rfl
    _ = _ := by ac_rfl

theorem posOp_rules (L : ℕ) (b c : ℝ≥0) (f : Set Site → ℝ≥0∞)
    (hf : Measurable f) (A : Finset Site) :
    posOp L b c 0 A = 0 ∧
      (∀ g : Set Site → ℝ≥0∞, (∀ C, f C ≤ g C) → posOp L b c f A ≤ posOp L b c g A) ∧
      ∀ g : Set Site → ℝ≥0∞, Measurable g →
        posOp L b c (f + g) A = posOp L b c f A + posOp L b c g A := by
  refine ⟨by simp [posOp], fun g h => mul_le_mul_right (lintegral_mono
    fun q => mul_le_mul_right (h _) _) _, fun g _ => ?_⟩
  simp only [posOp, Pi.add_apply, mul_add]
  have hm : Measurable (fun q => mass (later A q) * f (later A q)) :=
    (measurable_mass.comp (later_measurable A)).mul (hf.comp (later_measurable A))
  rw [lintegral_add_left hm, mul_add]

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
    later A (Bridge.toBondConfig p.1, Bridge.toBondConfig p.2) = K (wire A p) x := by
  ext v
  simp only [later, bond_wire A p, Bridge.cluster_toBondConfig, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, hv⟩
    exact (show (openGraph _).Reachable x a from seed_subset_wire hx p ha).trans hv
  · exact fun hv => ⟨x, hx, hv⟩

noncomputable abbrev shapes (L : ℕ) (b c : ℝ≥0) (A : Finset Site) :=
  (seedLaw L b c).map (later A)

private theorem map_later (L : ℕ) (b c : ℝ≥0) {A : Finset Site} {x : Site} (hx : x ∈ A) :
    shapes L b c A =
      (law (wiredProfile A (prof L c) (prof L (c - b)))).map (fun ω => K ω x) := by
  simp only [shapes, seedLaw, Bridge.percolationMeasure_eq_map]
  rw [Measure.map_prod_map _ _ Bridge.measurable_toBondConfig Bridge.measurable_toBondConfig,
    Measure.map_map (later_measurable A) (Bridge.measurable_toBondConfig.prodMap
      Bridge.measurable_toBondConfig), ← map_wire, Measure.map_map
      (PercLib.Percolation.Bond.measurable_cluster _) (meas_wire _)]
  congr 1
  exact funext (later_wire hx)

private theorem mass_inner_le {A : Finset Site} {x : Site} (hx : x ∈ A) (ω : Cfg) :
    mass (K (ω ∪ inner A) x) ≤ ∑ z ∈ A, mass (K ω z) := by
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

private theorem wired_mean_lt_top (L : ℕ) (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} {x : Site} (hx : x ∈ A) :
    (∫⁻ ω, mass (K ω x) ∂law (wiredProfile A (prof L c) (prof L (c - b)))) < ⊤ := by
  classical
  let q := prof L c
  have hm (z : Site) : Measurable fun ω : Cfg => mass (K ω z) :=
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
  apply lt_of_le_of_lt hle
  rw [← force_law, lintegral_map (hm x) (by fun_prop)]
  apply lt_of_le_of_lt (lintegral_mono (mass_inner_le hx))
  rw [lintegral_finsetSum _ fun a _ => hm a]
  apply ENNReal.sum_lt_top.mpr
  intro a _
  change PercLib.Percolation.Bond.chi (prof L c) a < ⊤
  rw [PercLib.Percolation.Bond.chi_eq_of_transitive _ (Bridge.boxKernel_transitive L) c a 0,
    ← Bridge.susceptibility_eq_chi]
  exact susceptibility_lt_top hc

private theorem ae_wired_finite (L : ℕ) (b c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} {x : Site} (hx : x ∈ A) :
    ∀ᵐ ω ∂law (wiredProfile A (prof L c) (prof L (c - b))), (K ω x).Finite := by
  filter_upwards [ae_lt_top (measurable_mass.comp (PercLib.Percolation.Bond.measurable_cluster x))
    (wired_mean_lt_top L b c hc hx).ne] with ω h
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

private theorem split_cluster (L : ℕ) {l t : ℝ≥0} (hlt : l ≤ t) (q : Edge → unitInterval)
    (x : Site) (hfin : ∀ᵐ ω ∂law q, (K ω x).Finite)
    (hout : ∀ B : Finset Site, law q (atom x B) ≠ 0 → ∀ e ∈ outer B, q e = prof L l e) :
    let μ := (law q).prod (law (prof L (t - l)))
    μ.map (fun p => K (p.1 ∪ p.2) x) =
      Measure.sum fun B : Finset Site => law q (atom x B) • shapes L l t B := by
  classical
  intro μ
  let Y := fun p : Cfg × Cfg => K (p.1 ∪ p.2) x
  have hY : Measurable Y := (PercLib.Percolation.Bond.measurable_cluster x).comp
    (measurable_fst.union measurable_snd)
  ext E hE
  rw [Measure.map_apply hY hE, Measure.sum_apply _ hE]
  let S := fun B : Finset Site => Prod.fst ⁻¹' atom x B ∩ Y ⁻¹' E
  have hu : (⋃ B, S B) =ᵐ[μ] Y ⁻¹' E := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := law (prof L (t - l)))).ae hfin] with p hp
    simp only [S, mem_iUnion, mem_inter_iff, mem_preimage, atom, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hp.toFinset, hp.coe_toFinset.symm, h⟩⟩
  have hd : Pairwise fun a b => Disjoint (S a) (S b) := by
    rintro A B hAB
    exact Set.disjoint_left.2 fun _ h₁ h₂ => hAB (Finset.coe_inj.mp (h₁.1.symm.trans h₂.1))
  rw [← measure_congr hu, measure_iUnion hd fun B =>
    ((atom_meas x B).preimage measurable_fst).inter (hE.preimage hY)]
  apply tsum_congr
  intro B
  rw [smul_apply, smul_eq_mul]
  by_cases hμ : law q (atom x B) = 0
  · rw [hμ, zero_mul]
    exact measure_mono_null inter_subset_left (by
      change ((law q).prod _ ) (Prod.fst ⁻¹' atom x B) = 0
      rw [← Measure.map_apply measurable_fst (atom_meas x B), measurePreserving_fst.map_eq, hμ])
  have hx : x ∈ B := by
    by_contra hn
    exact hμ (by
      have hem : atom x B = ∅ := Set.eq_empty_of_forall_notMem fun ω h =>
        hn (show x ∈ (B : Set Site) from (show K ω x = B from h) ▸
          PercLib.Percolation.Bond.mem_cluster_self ω x)
      rw [hem, measure_empty])
  let D := (fun ω : Cfg => K ω x) ⁻¹' E
  have hD : MeasurableSet D := hE.preimage (PercLib.Percolation.Bond.measurable_cluster x)
  have hs : S B = Prod.fst ⁻¹' atom x B ∩ hybrid B ⁻¹' D := by
    ext p
    exact and_congr_right fun h => by
      change K (p.1 ∪ p.2) x ∈ E ↔ K (hybrid B p) x ∈ E
      rw [cluster_hybrid B p x h]
  rw [hs, joint_atom_hybrid _ _ _ _ hx hD, ← Measure.map_apply (meas_hybrid B) hD,
    map_hybrid L hlt B q (hout B hμ), map_later L l t hx,
    Measure.map_apply (PercLib.Percolation.Bond.measurable_cluster _) hE]

private theorem subset_later (A : Finset Site) (p : Sample) : (A : Set Site) ⊆ later A p :=
  fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_cluster_self _ _⟩

private theorem subset_of_atom (L : ℕ) (s l : ℝ≥0) (A B : Finset Site)
    (h : shapes L s l A {(B : Set Site)} ≠ 0) : A ⊆ B := by
  rw [Measure.map_apply (later_measurable A) (measurableSet_singleton _)] at h
  obtain ⟨p, hp⟩ := nonempty_of_measure_ne_zero h
  intro z hz
  change z ∈ (B : Set Site)
  rw [← show later A p = B from hp]
  exact subset_later A p hz

private theorem union_wired (L : ℕ) {s l t : ℝ≥0} (hsl : s ≤ l) (hlt : l ≤ t)
    (A : Finset Site) :
    ((law (wiredProfile A (prof L l) (prof L (l - s)))).prod (law (prof L (t - l)))).map
      (fun p : Cfg × Cfg => p.1 ∪ p.2) = law (wiredProfile A (prof L t) (prof L (t - s))) := by
  unfold law
  rw [prodBernoulli_prod_map_union]
  congr 1
  funext e
  by_cases hi : e ∈ inner A
  · simp [wiredProfile, hi]
  by_cases ho : e ∈ outer A
  · simp only [wiredProfile, hi, ho, ↓reduceIte]
    rw [← intensityProfile_add, add_tsub_cancel_of_le hlt]
  · simp only [wiredProfile, hi, ho, ↓reduceIte]
    rw [← intensityProfile_add]
    congr 2
    rw [add_comm, tsub_add_tsub_cancel hlt hsl]

private theorem shapes_comp (L : ℕ) {s l t : ℝ≥0} (hsl : s ≤ l) (hlt : l ≤ t)
    (hl : (l : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    shapes L s t A = Measure.sum fun B : Finset Site =>
      shapes L s l A {(B : Set Site)} • shapes L l t B := by
  obtain ⟨x, hx⟩ := hA
  let q := wiredProfile A (prof L l) (prof L (l - s))
  have heq (B : Finset Site) : shapes L s l A {(B : Set Site)} = law q (atom x B) := by
    rw [map_later L s l hx, Measure.map_apply (PercLib.Percolation.Bond.measurable_cluster _)
      (measurableSet_singleton _)]
    rfl
  simp_rw [heq]
  rw [map_later L s t hx, ← union_wired L hsl hlt A,
    Measure.map_map (PercLib.Percolation.Bond.measurable_cluster _)
      (measurable_fst.union measurable_snd)]
  apply split_cluster L hlt q x (ae_wired_finite L s l hl hx)
  intro B hB e he
  have hAB := subset_of_atom L s l A B (heq B ▸ hB)
  have heA : e ∈ outer A := fun z hz ha => he z hz (hAB ha)
  have hin : e ∉ inner A := by
    induction e using Sym2.ind with
    | _ u v => exact fun hin => heA u (Sym2.mem_mk_left _ _) (hin u (Sym2.mem_mk_left _ _))
  simp [q, wiredProfile, heA, hin]

noncomputable abbrev rootShape (L : ℕ) (s : ℝ≥0) :=
  (percolationMeasure L s).map (fun ω => cluster ω 0)

private theorem rootShape_perc (L : ℕ) (s : ℝ≥0) :
    rootShape L s = (law (prof L s)).map (fun ω => K ω 0) := by
  rw [rootShape, Bridge.percolationMeasure_eq_map, Measure.map_map (Bridge.measurable_cluster _)
    Bridge.measurable_toBondConfig]
  congr 1
  exact funext fun ω => Bridge.cluster_toBondConfig ω 0

private theorem rootShape_comp (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (hs : (s : ℝ≥0∞) < criticalIntensity L) :
    rootShape L t = Measure.sum fun B : Finset Site =>
      rootShape L s {(B : Set Site)} • shapes L s t B := by
  simp_rw [rootShape_perc, Measure.map_apply (PercLib.Percolation.Bond.measurable_cluster _)
    (measurableSet_singleton _)]
  have h := PercLib.Percolation.Bond.law_intensityProfile_add (Bridge.boxKernel L) s (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  rw [h, Measure.map_map (PercLib.Percolation.Bond.measurable_cluster _)
    (measurable_fst.union measurable_snd)]
  apply split_cluster L hst _ 0 _ (fun _ _ _ _ => rfl)
  apply PercLib.Percolation.Bond.ae_cluster_finite_of_chi_lt_top
  rw [← Bridge.susceptibility_eq_chi]
  exact susceptibility_lt_top hs

theorem meas_finLift {R : Type*} [Zero R] [MeasurableSpace R]
    (F : Finset Site → R) : Measurable (finLift F) := by
  apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
  apply Set.Countable.ofPred_finite.mono
  intro C h
  by_contra hn
  change ¬ C.Finite at hn
  exact h (by simp [finLift, hn])

private theorem ae_shapes_finite (L : ℕ) (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) : ∀ᵐ C ∂shapes L s t A, C.Finite := by
  obtain ⟨x, hx⟩ := hA
  rw [map_later L s t hx, ae_map_iff (PercLib.Percolation.Bond.measurable_cluster x).aemeasurable
    Set.Countable.ofPred_finite.measurableSet]
  exact ae_wired_finite L s t ht hx

private theorem ae_meas_of_finite {μ : Measure (Set Site)} (hμ : ∀ᵐ C ∂μ, C.Finite)
    {R : Type*} [Zero R] [MeasurableSpace R] (F : Set Site → R) : AEMeasurable F μ := by
  apply (meas_finLift (fun B : Finset Site => F B)).aemeasurable.congr
  filter_upwards [hμ] with C h
  simp [finLift, h]

private theorem lintegral_atoms {μ : Measure (Set Site)} (hμ : ∀ᵐ C ∂μ, C.Finite)
    (F : Set Site → ℝ≥0∞) : ∫⁻ C, F C ∂μ = ∑' B : Finset Site, μ {(B : Set Site)} * F B := by
  let g := fun (B : Finset Site) => ({(B : Set Site)} : Set (Set Site)).indicator (fun _ => F B)
  have he : F =ᵐ[μ] fun C => ∑' B, g B C := by
    filter_upwards [hμ] with C h
    rw [tsum_eq_single h.toFinset]
    · simp [g]
    · exact fun B hn => indicator_of_notMem (fun he => hn (Finset.coe_inj.mp
        ((show C = B from he).symm.trans h.coe_toFinset.symm))) _
  have hmeas (B : Finset Site) : Measurable (g B) :=
    measurable_const.indicator (measurableSet_singleton _)
  rw [lintegral_congr_ae he, lintegral_tsum fun B => (hmeas B).aemeasurable]
  exact tsum_congr fun B => by
    dsimp only [g]
    rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]

noncomputable abbrev coef (L : ℕ) (s t : ℝ≥0) (A : Finset Site) :=
  susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞))

private theorem chi_ne_zero (L : ℕ) (s : ℝ≥0) : susceptibility L s ≠ 0 :=
  (zero_lt_one.trans_le (one_le_susceptibility L s)).ne'

private theorem coef_eq (L : ℕ) (s t : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) :
    coef L s t A = susceptibility L s * (susceptibility L t)⁻¹ * (A.card : ℝ≥0∞)⁻¹ := by
  have h0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [coef, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (chi_ne_zero L t)) (Or.inr h0), mul_assoc]

private theorem pos_shapes (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (f : Set Site → ℝ≥0∞)
    (hf : Measurable f) : posOp L s t f A =
      coef L s t A * ∫⁻ C, mass C * f C ∂shapes L s t A := by
  rw [shapes, lintegral_map (f := fun C => mass C * f C) (measurable_mass.mul hf) (later_measurable A)]

theorem pos_comp (L : ℕ) {s l t : ℝ≥0} (hsl : s ≤ l) (hlt : l ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    (f : Set Site → ℝ≥0∞) (hf : Measurable f) :
    posOp L s l (finLift (posOp L l t f)) A = posOp L s t f A := by
  have hl := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hlt) ht
  rw [pos_shapes _ _ _ _ _ (meas_finLift _), lintegral_atoms (ae_shapes_finite L s l hl hA),
    pos_shapes _ _ _ _ _ hf, shapes_comp L hsl hlt hl hA, lintegral_sum_measure,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro B
  simp only [lintegral_smul_measure, smul_eq_mul, finLift_coe, mass, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]
  by_cases hB : shapes L s l A {(B : Set Site)} = 0
  · simp [hB]
  have hn := hA.mono (subset_of_atom L s l A B hB)
  have h0 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  rw [pos_shapes _ _ _ _ _ hf, coef_eq L s l hA, coef_eq L l t hn, coef_eq L s t hA]
  symm
  calc _ = _ * ((susceptibility L l)⁻¹ * susceptibility L l) *
      ((B.card : ℝ≥0∞)⁻¹ * B.card) := by
        rw [ENNReal.inv_mul_cancel (chi_ne_zero _ _) (susceptibility_lt_top hl).ne,
          ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), mul_one, mul_one]
    _ = _ := by ac_rfl

noncomputable abbrev wgt (L : ℕ) (s : ℝ≥0) (B : Finset Site) :=
  rootShape L s {(B : Set Site)} * ((B.card : ℝ≥0∞) / susceptibility L s)

noncomputable abbrev marginal (L : ℕ) (s : ℝ≥0) :=
  (rootedLaw L s).map Prod.fst

theorem marginal_atoms (L : ℕ) (s : ℝ≥0) : marginal L s =
    Measure.sum fun B : Finset Site => wgt L s B • Measure.dirac (B : Set Site) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [marginal, lintegral_map hf measurable_fst, lintegral_rootedLaw, lintegral_sum_measure,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro B
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simp only [wgt, rootShape, Measure.map_apply (Bridge.measurable_cluster _) (measurableSet_singleton _),
    tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, nsmul_eq_mul, div_eq_mul_inv]
  ac_rfl

private theorem volume_marginal (L : ℕ) (s : ℝ≥0) (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℝ≥0∞) : volumeBiased L s f = ∫⁻ C, f C ∂marginal L s := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hs (fun C => mass C * f C), marginal_atoms, lintegral_sum_measure,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro B
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mass, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, wgt, rootShape, Measure.map_apply (Bridge.measurable_cluster _)
      (measurableSet_singleton _), div_eq_mul_inv]
  ac_rfl

noncomputable abbrev row (L : ℕ) (s t : ℝ≥0) (B : Finset Site) :=
  coef L s t B • (shapes L s t B).withDensity mass

private theorem marginal_density (L : ℕ) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    marginal L t = (susceptibility L t)⁻¹ • (rootShape L t).withDensity mass := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [← volume_marginal _ _ ht, volumeBiased, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_mass hf, rootShape,
    lintegral_map (measurable_mass.mul hf) (Bridge.measurable_cluster _), smul_eq_mul, div_eq_mul_inv,
    mul_comm]
  rfl

private theorem root_empty (L : ℕ) (s : ℝ≥0) : rootShape L s {(↑(∅ : Finset Site) : Set Site)} = 0 := by
  rw [rootShape, Measure.map_apply (Bridge.measurable_cluster 0) (measurableSet_singleton _)]
  apply measure_mono_null _ measure_empty
  intro ω h
  have h0 := mem_cluster_self ω 0
  rw [show cluster ω 0 = (↑(∅ : Finset Site) : Set Site) from h] at h0
  exact (Finset.notMem_empty _ h0).elim

theorem marginal_rows (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) : marginal L t =
      Measure.sum fun B : Finset Site => wgt L s B • row L s t B := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  rw [marginal_density L t ht, rootShape_comp L hst hs, withDensity_sum]
  ext E hE
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hE, Measure.sum_apply _ hE,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro B
  simp only [withDensity_smul_measure, smul_apply, smul_eq_mul, row, wgt]
  rcases B.eq_empty_or_nonempty with rfl | hn
  · rw [root_empty]; simp
  have h0 : (B.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  rw [coef_eq L s t hn, div_eq_mul_inv]
  calc _ = _ * ((susceptibility L s)⁻¹ * susceptibility L s) *
      ((B.card : ℝ≥0∞)⁻¹ * B.card) := by
        rw [ENNReal.inv_mul_cancel (chi_ne_zero _ _) (susceptibility_lt_top hs).ne,
          ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), mul_one, mul_one]
    _ = _ := by ring

theorem wgt_nonempty {L : ℕ} {s : ℝ≥0} {B : Finset Site} (hw : wgt L s B ≠ 0) :
    B.Nonempty := by
  rcases B.eq_empty_or_nonempty with rfl | h
  · exact (hw (by simp [wgt])).elim
  · exact h

private theorem coef_nonzero {L : ℕ} {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) : coef L s t A ≠ 0 := by
  rw [coef_eq L s t hA]
  exact mul_ne_zero (mul_ne_zero (chi_ne_zero L s)
    (ENNReal.inv_ne_zero.mpr (susceptibility_lt_top ht).ne))
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

private theorem coef_finite {L : ℕ} {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) : coef L s t A ≠ ⊤ := by
  rw [coef_eq L s t hA]
  have h0 : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (susceptibility_lt_top hs).ne
    (ENNReal.inv_ne_top.mpr (chi_ne_zero L t))) (ENNReal.inv_ne_top.mpr h0)

theorem wgt_finite (L : ℕ) (s : ℝ≥0) (B : Finset Site) : wgt L s B ≠ ⊤ :=
  ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (chi_ne_zero L s))

private theorem pos_row (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (f : Set Site → ℝ≥0∞)
    (hf : Measurable f) : posOp L s t f A = ∫⁻ C, f C ∂row L s t A := by
  rw [pos_shapes _ _ _ _ _ hf, row, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ measurable_mass hf, smul_eq_mul]
  rfl

theorem row_total (L : ℕ) (s t : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) :
    row L s t A univ = seedSpatialMoment L s t 0 A := by
  rw [← posOp_one L s t hA, pos_row L s t A 1 (measurable_const (a := (1 : ℝ≥0∞)))]
  simp

theorem row_finite {L : ℕ} {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty) :
    row L s t A univ ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hA
  rw [row, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    map_later L s t hx, lintegral_map measurable_mass (PercLib.Percolation.Bond.measurable_cluster _)]
  exact ENNReal.mul_ne_top (coef_finite hs ⟨x, hx⟩) (wired_mean_lt_top L s t ht hx).ne

theorem pos_mean (L : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) (hf : Measurable f) :
    volumeBiased L s (finLift (posOp L s t f)) = volumeBiased L t f := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  rw [volume_marginal _ _ hs, volume_marginal _ _ ht, marginal_atoms, marginal_rows L hst ht,
    lintegral_sum_measure, lintegral_sum_measure]
  apply tsum_congr
  intro B
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, finLift_coe,
    pos_row _ _ _ _ _ hf]

noncomputable abbrev cOp (L : ℕ) (b c : ℝ≥0) (f : Set Site → ℂ) (A : Finset Site) :=
  (chiReal L b / (chiReal L c * A.card)) •
    ∫ q, (mass (later A q)).toReal • f (later A q) ∂seedLaw L b c

private theorem shapes_mass_ae {L : ℕ} {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) : ∀ᵐ C ∂shapes L s t A, mass C < ⊤ := by
  filter_upwards [ae_shapes_finite L s t ht hA] with C h
  exact ENat.toENNReal_lt_top.mpr (Set.encard_lt_top_iff.mpr h)

theorem cOp_row (L : ℕ) (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {A : Finset Site} (hA : A.Nonempty) (f : Set Site → ℂ) :
    cOp L s t f A = ∫ C, f C ∂row L s t A := by
  rw [row, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul measurable_mass
    (shapes_mass_ae ht hA), integral_map (later_measurable A).aemeasurable
      (ae_meas_of_finite (ae_shapes_finite L s t ht hA) _).aestronglyMeasurable]
  simp only [cOp, coef, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, chiReal_coe]

theorem integrable_seed {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : Finset Site} (hA : A.Nonempty)
    {f : Set Site → ℂ} (hf : Integrable f (row L s t A)) :
    Integrable (fun q => (mass (later A q)).toReal • f (later A q)) (seedLaw L s t) := by
  have hs := lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hst) ht
  have h := (integrable_smul_measure (coef_nonzero ht hA) (coef_finite hs hA)).mp hf
  exact ((integrable_withDensity_iff_integrable_smul' measurable_mass
    (shapes_mass_ae ht hA)).mp h).comp_measurable (later_measurable A)

end Z6.Auxiliary52

end
