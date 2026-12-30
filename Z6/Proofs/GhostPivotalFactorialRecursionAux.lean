module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Combinatorics.PivotalOrder
import Z6.Foundations.TreeGraphBounds
import Z6.Spatial.PivotalPathSwitchingAux
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# First pivotal bond of a marked cluster

The first bond of each selected subset separates the unmarked root cluster from the remaining
selected bonds.
-/

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

@[expose] public section

namespace Z6

namespace Auxiliary109

open SimpleGraph TreeWitnesses ProbabilityTheory

abbrev Marks := Site → Bool
abbrev Config := Bond → Bool
abbrev Sample := Config × Marks
private noncomputable abbrev edge := Auxiliary218.mkBond

private theorem reach_iff {ω : Config} {u v : Site} :
    (openGraph ω).Reachable u v ↔ v ∈ cluster ω u :=
  reachable_iff_reflTransGen u v

theorem closeAt_update_false (U : Finset Site) (ω : Config) (e : Bond) :
    closeAt U (Function.update ω e false) = Function.update (closeAt U ω) e false := by
  ext f
  by_cases h : f = e
  · subst f
    simp [closeAt]
  · simp [closeAt, Function.update_of_ne h]

private theorem closeAt_update_true (U : Finset Site) (ω : Config) {x v : Site}
    (hx : x ∉ U) (hv : v ∉ U) (hxv : x ≠ v) :
    closeAt U (Function.update ω (edge x v) true) =
      Function.update (closeAt U ω) (edge x v) true := by
  ext f
  by_cases h : f = edge x v
  · subst f
    have hn : ¬ ∃ z ∈ U, z ∈ (edge x v).1 := by
      rw [Auxiliary218.mkBond_val hxv]
      rintro ⟨z, hz, hm⟩
      rcases Sym2.mem_iff.1 hm with rfl | rfl
      · exact hx hz
      · exact hv hz
    simp only [closeAt, hn, ↓reduceIte, Function.update_self]
  · simp [closeAt, Function.update_of_ne h]

private theorem cut_le (ω : Config) (e : Bond) : Function.update ω e false ≤ ω := by
  intro f
  by_cases hf : f = e
  · subst f
    simp
  · simp [Function.update_of_ne hf]

theorem cluster_avoids {U : Finset Site} {ω : Config} {u v : Site} (hu : u ∉ U)
    (hv : v ∈ cluster (closeAt U ω) u) : v ∉ U :=
  Auxiliary257.notMem_of_mem_cluster_closeAt hu hv

private theorem closeAt_union (U A : Finset Site) (ω : Config) :
    closeAt A (closeAt U ω) = closeAt (U ∪ A) ω := by
  ext e
  by_cases hU : ∃ x ∈ U, x ∈ e.1 <;> by_cases hA : ∃ x ∈ A, x ∈ e.1 <;>
    simp [closeAt, Finset.mem_union, or_and_right, exists_or, hU, hA]

private theorem closeAt_edge_eq (U A : Finset Site) (ω : Config) {x v : Site}
    (hx : x ∈ A) (hne : x ≠ v) (b : Bool) :
    closeAt (U ∪ A) (Function.update ω (edge x v) b) = closeAt (U ∪ A) ω := by
  ext f
  by_cases h : f = edge x v
  · subst f
    have h' : ∃ z ∈ U ∪ A, z ∈ (edge x v).1 :=
      ⟨x, Finset.mem_union_right _ hx, (Auxiliary218.mkBond_val hne).symm ▸ Sym2.mem_mk_left _ _⟩
    simp only [closeAt, h', ↓reduceIte]
  · simp [closeAt, Function.update_of_ne h]

private theorem exterior_cluster {ω : Config} {u v : Site} {A : Finset Site}
    (hA : cluster ω u = ↑A) (hv : v ∉ A) :
    cluster (closeAt A ω) v = cluster ω v := by
  have havoid {z : Site} (hz : z ∈ cluster ω v) : z ∉ A := by
    intro hzA
    have heq := (cluster_eq_of_mem hz).symm.trans (cluster_eq_of_mem
      (show z ∈ cluster ω u by rwa [hA]))
    exact hv (by rw [← Finset.mem_coe, ← hA, ← heq]; exact mem_cluster_self ω v)
  refine Subset.antisymm (cluster_mono (Auxiliary13.closeAt_le A ω) v) ?_
  intro z hz
  induction hz with
  | refl => exact mem_cluster_self _ _
  | @tail a b hp hab ih =>
    refine ih.tail ⟨hab.1, ?_⟩
    have ha := havoid hp
    have hb := havoid (hp.tail hab)
    have hn : ¬ ∃ z ∈ A, z ∈ s(a, b) := by
      rintro ⟨z, hz, hm⟩
      rcases Sym2.mem_iff.1 hm with rfl | rfl
      · exact ha hz
      · exact hb hz
    simpa only [closeAt, hn, ↓reduceIte] using hab.2

private theorem cluster_glue {ω : Config} {u x v : Site} {e : Bond}
    (he : e.1 = s(x, v)) (ho : ω e = true)
    (hx : x ∈ cluster (Function.update ω e false) u) :
    cluster ω u =
      cluster (Function.update ω e false) u ∪ cluster (Function.update ω e false) v := by
  let τ := Function.update ω e false
  refine Subset.antisymm ?_ ?_
  · intro z hz
    induction hz with
    | refl => exact Or.inl (mem_cluster_self _ _)
    | @tail a b hp hab ih =>
      obtain ⟨hne, hopen⟩ := hab
      let f : Bond := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩
      by_cases hf : f = e
      · have hb : b ∈ e.1 := hf ▸ (Sym2.mem_mk_right a b : b ∈ f.1)
        rw [he, Sym2.mem_iff] at hb
        rcases hb with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr (mem_cluster_self _ _)
      · have hf' : τ f = true := (Function.update_of_ne hf _ _).trans hopen
        rcases ih with h | h
        · exact Or.inl (h.tail ⟨hne, hf'⟩)
        · exact Or.inr (h.tail ⟨hne, hf'⟩)
  · intro z hz
    rcases hz with hz | hz
    · exact cluster_mono (cut_le ω e) _ hz
    · have hv := Auxiliary218.mem_cluster_of_bond e he (cluster_mono (cut_le ω e) _ hx) ho
      exact (cluster_eq_of_mem hv) ▸ (cluster_mono (cut_le ω e) v hz)

def hit (U : Finset Site) (u : Site) : Set Sample :=
  {p | ∃ v ∈ clusterOff U p.1 u, p.2 v = true}

def pivots (U : Finset Site) (u : Site) (p : Sample) : Set Bond :=
  {e | closeAt U p.1 e = true ∧ (Function.update p.1 e false, p.2) ∉ hit U u}

noncomputable def count (n : ℕ) (U : Finset Site) (u : Site) (p : Sample) : ℝ≥0∞ :=
  (hit U u).indicator (fun p => ((pivots U u p).ncard.choose n : ℝ≥0∞)) p

theorem measurable_hit (U : Finset Site) (u : Site) : MeasurableSet (hit U u) := by
  have heq : hit U u = ⋃ v : Site, {p : Sample | v ∈ clusterOff U p.1 u ∧ p.2 v = true} := by
    ext p
    simp [hit]
  rw [heq]
  apply MeasurableSet.iUnion
  intro v
  have hm : Measurable (fun p : Sample => p.2 v) := (measurable_pi_apply v).comp measurable_snd
  exact ((Auxiliary107.measurable_connectionOff U u v).preimage measurable_fst).inter
    (hm (measurableSet_singleton true))

private theorem measurable_pivot (U : Finset Site) (u : Site) (e : Bond) :
    MeasurableSet {p : Sample | e ∈ pivots U u p} :=
  (((measurable_pi_apply e).comp ((measurable_closeAt U).comp measurable_fst))
    (measurableSet_singleton true)).inter ((measurable_hit U u).compl.preimage (by fun_prop))

theorem measurable_count (n : ℕ) (U : Finset Site) (u : Site) :
    Measurable (count n U u) := by
  apply Measurable.indicator _ (measurable_hit U u)
  exact (measurable_of_countable (f := fun k : ℕ => (k.choose n : ℝ≥0∞))).comp
    (measurable_ncard.comp (Measurable.of_mem fun e =>
      measurableSet_setOfPred.mp (measurable_pivot U u e)))

private theorem pivot_connection {U : Finset Site} {u w : Site} {p : Sample}
    (hw : w ∈ clusterOff U p.1 u) (hm : p.2 w = true) {e : Bond} (he : e ∈ pivots U u p) :
    e ∈ pivotalBonds (closeAt U p.1) u w := by
  refine ⟨he.1, hw.2, fun h => he.2 ⟨w, ⟨hw.1, ?_⟩, hm⟩⟩
  rwa [closeAt_update_false]

private theorem pivot_orientation {U : Finset Site} {u : Site} {p : Sample} {e : Bond}
    (hh : p ∈ hit U u) (he : e ∈ pivots U u p) :
    ∃ x v : Site, e.1 = s(x, v) ∧ x ∈ clusterOff U (Function.update p.1 e false) u ∧
      v ∉ U ∧ v ∉ clusterOff U (Function.update p.1 e false) u := by
  obtain ⟨w, hw, hm⟩ := hh
  let ω := closeAt U p.1
  let C := cluster (Function.update ω e false) u
  have hP := pivot_connection hw hm he
  obtain ⟨x, hx, v, hv, hne, ho⟩ := Auxiliary218.exists_exit (mem_cluster_self _ _) hw.2 hP.2.2
  let f : Bond := ⟨s(x, v), Sym2.mk_isDiag_iff.not.mpr hne⟩
  have hfe : f = e := by
    by_contra hn
    exact hv (hx.tail ⟨hne, (Function.update_of_ne hn _ _).trans ho⟩)
  have hcut : clusterOff U (Function.update p.1 e false) u = C := by
    rw [clusterOff_of_notMem hw.1, closeAt_update_false]
  refine ⟨x, v, (congrArg Subtype.val hfe).symm, hcut ▸ hx, ?_, hcut ▸ hv⟩
  exact cluster_avoids hw.1 (Auxiliary218.mem_cluster_of_bond f rfl (cluster_mono (cut_le ω e) _ hx) ho)

def touching (A : Set Site) : Set Bond := {e | ∃ x ∈ A, x ∈ e.1}

private theorem cluster_eq_of_agree_touching {ω τ : Config} {u : Site}
    (h : Set.EqOn ω τ (touching (cluster ω u))) : cluster ω u = cluster τ u := by
  have hstep {a b : Site} (ha : a ∈ cluster ω u) (hne : a ≠ b) :
      ω ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ =
        τ ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
    h ⟨a, ha, Sym2.mem_mk_left _ _⟩
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | refl => exact mem_cluster_self _ _
    | @tail a b hpath hab ih =>
      exact ih.tail ⟨hab.1, (hstep hpath hab.1).symm.trans hab.2⟩
  · intro z hz
    induction hz with
    | refl => exact mem_cluster_self _ _
    | @tail a b _ hab ih =>
      exact ih.tail ⟨hab.1, (hstep ih hab.1).trans hab.2⟩

theorem clusterOff_eq_of_agree_touching {U : Finset Site} {ω τ : Config} {u : Site}
    (h : Set.EqOn ω τ (touching (clusterOff U ω u))) :
    clusterOff U ω u = clusterOff U τ u := by
  by_cases hu : u ∈ U
  · simp [clusterOff_of_mem hu]
  · simp only [clusterOff_of_notMem hu] at h ⊢
    apply cluster_eq_of_agree_touching
    intro e he
    simp only [closeAt, h he]

def unmarked (A : Set Site) : Set Marks := {η | ∀ x ∈ A, η x = false}

private theorem hit_iff_of_cut {U A : Finset Site} {u x v : Site} {p : Sample}
    (hx : x ∈ A) (hv : v ∉ U ∪ A)
    (hA : clusterOff U (Function.update p.1 (edge x v) false) u = ↑A)
    (hm : p.2 ∈ unmarked ↑A) (ho : p.1 (edge x v) = true) :
    p ∈ hit U u ↔ p ∈ hit (U ∪ A) v := by
  have hxK : x ∈ clusterOff U (Function.update p.1 (edge x v) false) u := by rwa [hA]
  have hu : u ∉ U := hxK.1
  have hxU : x ∉ U := cluster_avoids hu hxK.2
  have hvU : v ∉ U := fun h => hv (Finset.mem_union_left _ h)
  have hvA : v ∉ A := fun h => hv (Finset.mem_union_right _ h)
  have hne : x ≠ v := fun h => hvA (h ▸ hx)
  let ω := closeAt U p.1
  let τ := Function.update ω (edge x v) false
  have ht : τ = closeAt U (Function.update p.1 (edge x v) false) :=
    (closeAt_update_false _ _ _).symm
  have hτ : cluster τ u = ↑A := by
    rwa [clusterOff_of_notMem hu, ← ht] at hA
  have ho' : ω (edge x v) = true := by
    have hn : ¬ ∃ z ∈ U, z ∈ (edge x v).1 := by
      rw [Auxiliary218.mkBond_val hne]
      rintro ⟨z, hz, hz'⟩
      rcases Sym2.mem_iff.1 hz' with rfl | rfl
      · exact hxU hz
      · exact hvU hz
    simpa only [ω, closeAt, hn, ↓reduceIte] using ho
  have hglue := cluster_glue (Auxiliary218.mkBond_val hne) ho'
    (show x ∈ cluster τ u by rwa [hτ])
  have hext : cluster τ v = clusterOff (U ∪ A) p.1 v := by
    rw [← exterior_cluster hτ hvA, ht, closeAt_union, closeAt_edge_eq U A p.1 hx hne,
      clusterOff_of_notMem hv]
  have hcluster : clusterOff U p.1 u = (A : Set Site) ∪ clusterOff (U ∪ A) p.1 v := by
    rw [clusterOff_of_notMem hu]
    change cluster ω u = _
    change cluster ω u = cluster τ u ∪ cluster τ v at hglue
    rwa [hτ, hext] at hglue
  change (∃ z ∈ clusterOff U p.1 u, p.2 z = true) ↔
    ∃ z ∈ clusterOff (U ∪ A) p.1 v, p.2 z = true
  rw [hcluster]
  constructor
  · rintro ⟨z, hz | hz, hmark⟩
    · exact (Bool.false_ne_true ((hm z hz).symm.trans hmark)).elim
    · exact ⟨z, hz, hmark⟩
  · rintro ⟨z, hz, hmark⟩
    exact ⟨z, Or.inr hz, hmark⟩

private theorem pivots_exterior {U A : Finset Site} {u x v : Site} {p : Sample}
    (hx : x ∈ A) (hv : v ∉ U ∪ A)
    (hA : clusterOff U (Function.update p.1 (edge x v) false) u = ↑A)
    (hm : p.2 ∈ unmarked ↑A) (ho : p.1 (edge x v) = true) :
    pivots (U ∪ A) v p = pivots U u p \ touching ↑A := by
  have hne : x ≠ v := fun h => hv (Finset.mem_union_right _ (h ▸ hx))
  have he : edge x v ∈ touching ↑A :=
    ⟨x, hx, (Auxiliary218.mkBond_val hne).symm ▸ Sym2.mem_mk_left _ _⟩
  ext f
  by_cases hf : f ∈ touching (A : Set Site)
  · obtain ⟨a, ha, haf⟩ := (show ∃ a ∈ (A : Set Site), a ∈ f.1 from hf)
    have hz : closeAt (U ∪ A) p.1 f = false := by
      rw [closeAt, ite_eq_left ⟨a, Finset.mem_union_right _ ha, haf⟩]
    simp only [pivots, Set.mem_ofPred_eq, Set.mem_sdiff, hz, Bool.false_eq_true, hf, not_true_eq_false, and_false, false_and]
  · have hfe : f ≠ edge x v := fun h => hf (h ▸ he)
    have hconfig : closeAt (U ∪ A) p.1 f = closeAt U p.1 f := by
      rw [← closeAt_union, closeAt, ite_eq_right (show ¬ ∃ a ∈ A, a ∈ f.1 from hf)]
    have hA' : clusterOff U (Function.update (Function.update p.1 f false) (edge x v) false) u =
        ↑A := by
      rw [Function.update_comm hfe]
      rw [← hA]
      apply (clusterOff_eq_of_agree_touching ?_).symm
      intro g hg
      have hgf : g ≠ f := fun h => hf (by rwa [h, hA] at hg)
      exact (Function.update_of_ne hgf _ _).symm
    have hh := hit_iff_of_cut (p := (Function.update p.1 f false, p.2)) hx hv hA' hm
      ((Function.update_of_ne hfe.symm _ _).trans ho)
    simp only [pivots, Set.mem_ofPred_eq, Set.mem_sdiff, hf, not_false_eq_true, and_true,
      hconfig, hh]

private theorem choose_sum_after (n : ℕ) (P : Finset Bond) (rank : Bond → ℕ)
    (hi : Set.InjOn rank (P : Set Bond)) :
    P.card.choose (n + 1) = ∑ e ∈ P, (P.filter (fun f => rank e < rank f)).card.choose n := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · obtain ⟨e, he, hmin⟩ := Finset.exists_min_image P rank hP
      have htail : P.filter (fun f => rank e < rank f) = P.erase e := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hf, hr⟩ => ⟨fun h => (Nat.ne_of_lt hr) (congrArg rank h).symm, hf⟩,
          fun ⟨hne, hf⟩ => ⟨hf, lt_of_le_of_ne (hmin f hf) (fun h => hne (hi he hf h).symm)⟩⟩
      have hfilter (f : Bond) (hf : f ∈ P.erase e) :
          P.filter (fun g => rank f < rank g) = (P.erase e).filter (fun g => rank f < rank g) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hg, hr⟩ => ⟨⟨fun h => (not_lt_of_ge (hmin f (Finset.mem_of_mem_erase hf)))
          (h ▸ hr), hg⟩, hr⟩, fun ⟨⟨_, hg⟩, hr⟩ => ⟨hg, hr⟩⟩
      rw [← Finset.sum_erase_add _ _ he, htail,
        Finset.sum_congr rfl (fun f hf => by rw [hfilter f hf]),
        ← ih (P.erase e) (Finset.erase_ssubset he)
          (hi.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))]
      have hcard := Finset.card_erase_add_one he
      conv_lhs => rw [← hcard, Nat.choose_succ_succ]
      exact Nat.add_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
      simp

abbrev Exterior (U A : Finset Site) := {v : Site // v ∉ U ∪ A}

abbrev Contact (U : Finset Site) :=
  Σ A : Finset Site, Exterior U A × {x : Site // x ∈ A}

noncomputable def contactBond {U : Finset Site} (d : Contact U) : Bond :=
  Auxiliary218.mkBond (d.2.2 : Site) (d.2.1 : Site)

def closedGate {U : Finset Site} (u : Site) (d : Contact U) : Set Sample :=
  {p | clusterOff U p.1 u = ↑d.1 ∧ p.2 ∈ unmarked ↑d.1}

def openGate {U : Finset Site} (u : Site) (d : Contact U) : Set Sample :=
  {p | p.1 (contactBond d) = true ∧
    (Function.update p.1 (contactBond d) false, p.2) ∈ closedGate u d}

theorem contact_ne {U : Finset Site} (d : Contact U) :
    (d.2.2 : Site) ≠ (d.2.1 : Site) :=
  fun h => d.2.1.property (Finset.mem_union_right _ (h ▸ d.2.2.property))

private theorem hit_gate_iff {U : Finset Site} {u : Site} {p : Sample} {d : Contact U}
    (hd : p ∈ openGate u d) : p ∈ hit U u ↔ p ∈ hit (U ∪ d.1) d.2.1 :=
  hit_iff_of_cut d.2.2.property d.2.1.property hd.2.1 hd.2.2 hd.1

private theorem contact_pivot {U : Finset Site} {u : Site} {p : Sample} {d : Contact U}
    (hd : p ∈ openGate u d) : contactBond d ∈ pivots U u p := by
  have hx : (d.2.2 : Site) ∈ clusterOff U (Function.update p.1 (contactBond d) false) u := by
    rw [hd.2.1]
    exact d.2.2.property
  have hxU := cluster_avoids hx.1 hx.2
  have hvU : (d.2.1 : Site) ∉ U := fun h => d.2.1.property (Finset.mem_union_left _ h)
  have hcfg : Function.update p.1 (contactBond d) true = p.1 :=
    Function.update_eq_self_iff.2 hd.1.symm
  have hh := congrFun (closeAt_update_true U p.1 hxU hvU (contact_ne d)) (contactBond d)
  change closeAt U (Function.update p.1 (contactBond d) true) (contactBond d) =
    Function.update (closeAt U p.1) (contactBond d) true (contactBond d) at hh
  rw [hcfg, Function.update_self] at hh
  refine ⟨hh, ?_⟩
  rintro ⟨z, hz, hm⟩
  rw [hd.2.1] at hz
  exact Bool.false_ne_true ((hd.2.2 z hz).symm.trans hm)

private theorem contact_injective {U : Finset Site} {u : Site} {p : Sample} :
    Set.InjOn (contactBond (U := U)) {d | p ∈ openGate u d} := by
  intro d hd d' hd' he
  have hA : d.1 = d'.1 := Finset.coe_injective
    (hd.2.1.symm.trans (he ▸ hd'.2.1))
  have hp : s((d.2.2 : Site), (d.2.1 : Site)) = s((d'.2.2 : Site), (d'.2.1 : Site)) :=
    (Auxiliary218.mkBond_val (contact_ne d)).symm.trans
      ((congrArg Subtype.val he).trans (Auxiliary218.mkBond_val (contact_ne d')))
  obtain ⟨A, v, x⟩ := d
  obtain ⟨B, w, y⟩ := d'
  change A = B at hA
  subst B
  rcases Sym2.eq_iff.1 hp with ⟨hxy, hvw⟩ | ⟨hxw, _⟩
  · exact congrArg (Sigma.mk A) (Prod.ext (Subtype.ext hvw) (Subtype.ext hxy))
  · exact (w.property (Finset.mem_union_right _ (hxw ▸ x.property))).elim

private theorem contact_surjective {U : Finset Site} {u : Site} {p : Sample} {e : Bond}
    (hh : p ∈ hit U u) (he : e ∈ pivots U u p)
    (hfin : (clusterOff U (Function.update p.1 e false) u).Finite) :
    ∃ d : Contact U, p ∈ openGate u d ∧ contactBond d = e := by
  obtain ⟨x, v, hev, hx, hvU, hv⟩ := pivot_orientation hh he
  let A := hfin.toFinset
  have hA : (A : Set Site) = clusterOff U (Function.update p.1 e false) u :=
    hfin.coe_toFinset
  have hxA : x ∈ A := hfin.mem_toFinset.2 hx
  have hvA : v ∉ A := fun h => hv (hfin.mem_toFinset.1 h)
  have hvUA : v ∉ U ∪ A := by simp [hvU, hvA]
  let d : Contact U := ⟨A, ⟨v, hvUA⟩, ⟨x, hxA⟩⟩
  have hd : contactBond d = e := Subtype.ext ((Auxiliary218.mkBond_val (contact_ne d)).trans hev.symm)
  refine ⟨d, ?_, hd⟩
  change p.1 (contactBond d) = true ∧
    clusterOff U (Function.update p.1 (contactBond d) false) u = ↑A ∧ p.2 ∈ unmarked ↑A
  rw [hd, hA]
  refine ⟨?_, rfl, ?_⟩
  · have h := he.1
    unfold closeAt at h
    split_ifs at h; simp_all
  · intro z hz
    exact Bool.eq_false_iff.2 fun ho => he.2 ⟨z, hz, ho⟩

private theorem later_iff {U : Finset Site} {u w : Site} {p : Sample}
    (hw : w ∈ clusterOff U p.1 u) (hm : p.2 w = true)
    (path : (openGraph (closeAt U p.1)).Walk u w) (hp : path.IsPath)
    {d : Contact U} (hd : p ∈ openGate u d) {f : Bond} (hf : f ∈ pivots U u p) :
    path.edges.idxOf (contactBond d).1 < path.edges.idxOf f.1 ↔ f ∉ touching ↑d.1 := by
  let e := contactBond d
  have hA : cluster (Function.update (closeAt U p.1) e false) u = ↑d.1 := by
    rw [← closeAt_update_false, ← clusterOff_of_notMem hw.1]
    exact hd.2.1
  have he := pivot_connection hw hm (contact_pivot hd)
  have hfp := pivot_connection hw hm hf
  by_cases hfe : f = e
  · subst f
    have htouch : e ∈ touching ↑d.1 :=
      ⟨d.2.2, d.2.2.property, (Auxiliary218.mkBond_val (contact_ne d)).symm ▸ Sym2.mem_mk_left _ _⟩
    change path.edges.idxOf e.1 < path.edges.idxOf e.1 ↔ _
    simp only [lt_self_iff_false, htouch, not_true_eq_false]
  have hval : f.1 ≠ e.1 := fun h => hfe (Subtype.ext h)
  obtain ⟨hleft, hright⟩ := (Auxiliary21.key _ e path hp.isTrail.edges_nodup (Reachable.refl _)
    (Auxiliary21.not_reach he)).2 f.1 (Auxiliary21.mem_edges path hfp) hval
  have hdiff := fun heq => hval ((List.idxOf_inj (Auxiliary21.mem_edges path hfp)).1 heq)
  refine ⟨fun h ⟨z, hz, hz'⟩ => hright h z hz' (reach_iff.2 (hA.symm ▸ hz)), fun h => ?_⟩
  by_contra! hle
  have hlt : path.edges.idxOf f.1 < path.edges.idxOf e.1 := lt_of_le_of_ne hle hdiff
  obtain ⟨z, hz⟩ : ∃ z, z ∈ f.1 := by
    induction f.1 using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact h ⟨z, hA ▸ reach_iff.1 (hleft hlt z hz), hz⟩

theorem count_first (n : ℕ) (U : Finset Site) (u : Site) (p : Sample)
    (hfin : ∀ e : Bond, e ∈ pivots U u p →
      (clusterOff U (Function.update p.1 e false) u).Finite) :
    count (n + 1) U u p =
      ∑' d : Contact U, (openGate u d).indicator (count n (U ∪ d.1) d.2.1) p := by
  by_cases hh : p ∈ hit U u
  · obtain ⟨w, hw, hm⟩ := hh
    have hh : p ∈ hit U u := ⟨w, hw, hm⟩
    obtain ⟨path, hp⟩ := (reach_iff.2 hw.2).exists_isPath
    let P := pivots U u p
    let rank (e : Bond) := path.edges.idxOf e.1
    have hP : P.Finite := (pivotalBonds_finite hw.2).subset fun _ he => pivot_connection hw hm he
    have hi : Set.InjOn rank P := fun e he f _ h => Subtype.ext
      ((List.idxOf_inj (Auxiliary21.mem_edges path (pivot_connection hw hm he))).1 h)
    let D := {d : Contact U | p ∈ openGate u d}
    let E : D ≃ P := Equiv.ofBijective
      (fun d => ⟨contactBond d.1, contact_pivot d.2⟩)
      ⟨fun a b h => Subtype.ext (contact_injective a.2 b.2 (congrArg Subtype.val h)),
        fun e => by
          obtain ⟨d, hd, he⟩ := contact_surjective hh e.2 (hfin e e.2)
          exact ⟨⟨d, hd⟩, Subtype.ext he⟩⟩
    have hc := choose_sum_after n hP.toFinset rank (by simpa only [hP.coe_toFinset] using hi)
    calc
      _ = (P.ncard.choose (n + 1) : ℝ≥0∞) := by rw [count, indicator_of_mem hh]
      _ = ∑' e : P, ((P ∩ {f | rank e < rank f}).ncard.choose n : ℝ≥0∞) := by
        rw [← hP.coe_toFinset]
        let F (e : Bond) :=
          (((↑hP.toFinset : Set Bond) ∩ {f | rank e < rank f}).ncard.choose n : ℝ≥0∞)
        calc
          _ = ∑ e ∈ hP.toFinset, F e := by
            rw [Set.ncard_coe_finset, hc, Nat.cast_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            change _ = (({f ∈ (↑hP.toFinset : Set Bond) | rank e < rank f} :
              Set Bond).ncard.choose n : ℝ≥0∞)
            have hfilter : (↑(hP.toFinset.filter (fun f => rank e < rank f)) : Set Bond) =
                {f ∈ (↑hP.toFinset : Set Bond) | rank e < rank f} := by
              ext f
              simp
            rw [← hfilter, Set.ncard_coe_finset]
          _ = _ := (Finset.tsum_subtype hP.toFinset F).symm
      _ = ∑' d : D, ((P ∩ {f | rank (contactBond d.1) < rank f}).ncard.choose n : ℝ≥0∞) :=
        (E.tsum_eq (fun e : P => ((P ∩ {f | rank e < rank f}).ncard.choose n : ℝ≥0∞))).symm
      _ = ∑' d : D, count n (U ∪ d.1.1) d.1.2.1 p := by
        refine tsum_congr fun d => ?_
        rw [count, indicator_of_mem ((hit_gate_iff d.2).1 hh)]
        rw [pivots_exterior (p := p) d.1.2.2.property d.1.2.1.property d.2.2.1 d.2.2.2 d.2.1]
        have heq : P ∩ {f | rank (contactBond d.1) < rank f} = P \ touching ↑d.1.1 := by
          ext f
          exact and_congr_right (later_iff hw hm path hp d.2)
        rw [heq]
      _ = _ := by
        rw [tsum_subtype D (fun d => count n (U ∪ d.1) d.2.1 p)]
        exact tsum_congr fun d => by
          by_cases hd : p ∈ openGate u d <;> simp [D, hd]
  · rw [count, indicator_of_notMem hh]
    symm
    rw [tsum_eq_zero_iff]
    intro d
    by_cases hd : p ∈ openGate u d
    · rw [indicator_of_mem hd, count, indicator_of_notMem (fun h => hh ((hit_gate_iff hd).2 h))]
    · exact indicator_of_notMem hd _

def clusterEvent (U : Finset Site) (u : Site) (A : Finset Site) : Set Config :=
  {ω | clusterOff U ω u = (A : Set Site)}

theorem measurable_clusterEvent (U : Finset Site) (u : Site) (A : Finset Site) :
    MeasurableSet (clusterEvent U u A) := by
  have hm : Measurable (fun ω : Config => clusterOff U ω u) :=
    Measurable.of_mem fun v => measurableSet_setOfPred.mp (Auxiliary107.measurable_connectionOff U u v)
  exact hm (measurableSet_singleton _)

theorem measurable_unmarked (A : Set Site) : MeasurableSet (unmarked A) := by
  change MeasurableSet (Set.pi A (fun _ => {false}))
  exact MeasurableSet.pi (Set.to_countable A) fun _ _ => measurableSet_singleton _

theorem measurable_closedGate {U : Finset Site} (u : Site) (d : Contact U) :
    MeasurableSet (closedGate u d) :=
  (measurable_clusterEvent U u d.1).prod (measurable_unmarked ↑d.1)

theorem measurable_openGate {U : Finset Site} (u : Site) (d : Contact U) :
    MeasurableSet (openGate u d) := by
  have he : Measurable (fun p : Sample => p.1 (contactBond d)) :=
    (measurable_pi_apply _).comp measurable_fst
  have hu : Measurable (fun p : Sample => (Function.update p.1 (contactBond d) false, p.2)) := by
    fun_prop
  exact (he (measurableSet_singleton true)).inter ((measurable_closedGate u d).preimage hu)

theorem unmarked_mass (h : unitInterval) (A : Finset Site) :
    bernoulliPi (fun _ : Site => h) (unmarked ↑A) =
      ENNReal.ofReal ((1 - (h : ℝ)) ^ A.card) := by
  change bernoulliPi (fun _ : Site => h) (Set.pi (A : Set Site) (fun _ => {false})) = _
  rw [bernoulliPi_eq, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [Finset.prod_eq_pow_card (b := ENNReal.ofReal (1 - (h : ℝ))),
    ENNReal.ofReal_pow (sub_nonneg.mpr h.2.2)]
  intro a _
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
    (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq]

private theorem unmarked_null (h : unitInterval) (hh : 0 < (h : ℝ)) {A : Set Site}
    (hA : A.Infinite) : bernoulliPi (fun _ : Site => h) (unmarked A) = 0 := by
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := ENNReal.ofReal (1 - (h : ℝ))) ?_) ?_)
    bot_le
  · exact ENNReal.ofReal_lt_one.mpr (by linarith)
  · intro n
    obtain ⟨B, hB, hcard⟩ := hA.exists_subset_card_eq n
    calc
      _ ≤ bernoulliPi (fun _ : Site => h) (unmarked ↑B) :=
        measure_mono (show unmarked A ⊆ unmarked ↑B from fun _ hm b hb => hm b (hB hb))
      _ = _ := by rw [unmarked_mass, hcard, ENNReal.ofReal_pow (sub_nonneg.mpr h.2.2)]

theorem finite_cut_ae (μ : Measure Config) (h : unitInterval) (hh : 0 < (h : ℝ))
    (U : Finset Site) (u : Site) :
    ∀ᵐ p ∂μ.prod (bernoulliPi (fun _ : Site => h)), ∀ e, e ∈ pivots U u p →
      (clusterOff U (Function.update p.1 e false) u).Finite := by
  apply ae_all_iff.2
  intro e
  let C (p : Sample) := clusterOff U (Function.update p.1 e false) u
  have hset : {p : Sample | (C p).Finite} =
      ⋃ A : Finset Site, (fun p : Sample => Function.update p.1 e false) ⁻¹'
        clusterEvent U u A := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun hfin => ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩,
      fun ⟨A, hA⟩ => (show C p = (A : Set Site) from hA) ▸ A.finite_toSet⟩
  have hmeas : MeasurableSet {p : Sample | (C p).Finite} := by
    rw [hset]
    exact MeasurableSet.iUnion fun A => (measurable_clusterEvent U u A).preimage (by fun_prop)
  refine ((Measure.ae_prod_iff_ae_ae ((measurable_pivot U u e).compl.union hmeas : MeasurableSet
    {p : Sample | e ∉ pivots U u p ∨ (C p).Finite})).2 ?_).mono ?_
  · apply Filter.Eventually.of_forall
    intro ω
    by_cases hfin : (clusterOff U (Function.update ω e false) u).Finite
    · exact Filter.Eventually.of_forall fun _ => Or.inr hfin
    · refine (measure_eq_zero_iff_ae_notMem.1 (unmarked_null h hh hfin)).mono fun η hn => Or.inl ?_
      intro hp
      apply hn
      intro z hz
      exact Bool.eq_false_iff.2 fun ho => hp.2 ⟨z, hz, ho⟩
  · exact fun _ hp he => hp.resolve_left (fun hn => hn he)

end Auxiliary109

end Z6

end
